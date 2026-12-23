import Canon.Lemmas.ComplementaryLemmas.EtalePush.AffineLift
import Canon.Lemmas.ComplementaryLemmas.EtalePush.Trace
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

/-!
# Sections of étale sheaves on open subschemes

Sections of an étale sheaf are determined by their restrictions to the members of an open cover, and
they can be replaced by zero on an open and closed subscheme (`ComplementaryLemmas.exists_extend_zero`).
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) {U : X.Etale}

/-- Open subschemes that cover an étale scheme form an étale cover. -/
lemma ofArrows_etaleOpen_mem {ι : Type*} {W : ι → U.left.Opens} (hW : ⨆ i, W i = ⊤) :
    Sieve.ofArrows (fun i ↦ etaleOpen U (W i)) (fun i ↦ etaleOpen.ι U (W i)) ∈
      X.smallEtaleTopology U := by
  refine (ofArrows_mem_smallEtaleTopology_iff _).2 (Set.eq_univ_of_forall fun x ↦ ?_)
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hW.ge (Set.mem_univ x))
  exact Set.mem_iUnion.2 ⟨i, ⟨x, hi⟩, rfl⟩

/-- Sections of an étale sheaf are equal if they are equal on the members of an open cover. -/
lemma eq_of_forall_etaleOpen {ι : Type*} {W : ι → U.left.Opens} (hW : ⨆ i, W i = ⊤)
    {a b : F.obj.obj (op U)}
    (h : ∀ i, F.obj.map (etaleOpen.ι U (W i)).op a = F.obj.map (etaleOpen.ι U (W i)).op b) :
    a = b := by
  refine ((Presieve.isSheafFor_iff_generate _).2
    (isSheafFor_forget F (ofArrows_etaleOpen_mem hW))).isSeparatedFor.ext ?_
  rintro _ _ ⟨i⟩
  exact h i

/-- Sections that agree on an open subscheme `W` have the same inverse image under every map with
image in `W`. -/
lemma map_eq_of_forall_mem {Z : X.Etale} (g : Z ⟶ U) {W : U.left.Opens} (hg : ∀ z, g.left z ∈ W)
    {a b : F.obj.obj (op U)}
    (h : F.obj.map (etaleOpen.ι U W).op a = F.obj.map (etaleOpen.ι U W).op b) :
    F.obj.map g.op a = F.obj.map g.op b := by
  let k : Z.left ⟶ W.toScheme := IsOpenImmersion.lift W.ι g.left (by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨_, hg z⟩, rfl⟩)
  have hk : k ≫ W.ι = g.left := IsOpenImmersion.lift_fac _ _ _
  let k' : Z ⟶ etaleOpen U W := MorphismProperty.Over.homMk k
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.hom) hk).trans
      (MorphismProperty.Over.w g)))
  have hk' : k' ≫ etaleOpen.ι U W = g := MorphismProperty.Over.Hom.ext hk
  rw [← hk', op_comp, Functor.map_comp_apply, Functor.map_comp_apply, h]

/-- A section of an étale sheaf can be replaced by zero on an open and closed part. -/
lemma exists_extend_zero {W W' : U.left.Opens} (h : IsCompl W W') (a : F.obj.obj (op U)) :
    ∃ b : F.obj.obj (op U), F.obj.map (etaleOpen.ι U W).op b = F.obj.map (etaleOpen.ι U W).op a ∧
      F.obj.map (etaleOpen.ι U W').op b = 0 := by
  let Z (i : Bool) : U.left.Opens := bif i then W else W'
  have hZ : ⨆ i, Z i = ⊤ := iSup_bool_eq.trans h.sup_eq_top
  let t (i : Bool) : F.obj.obj (op (etaleOpen U (Z i))) :=
    if i then F.obj.map (etaleOpen.ι U (Z i)).op a else 0
  obtain ⟨b, hb, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1
    ((Presieve.isSheafFor_iff_generate _).2 (isSheafFor_forget F (ofArrows_etaleOpen_mem hZ))) t
    fun i j V gi gj hg ↦ by
      have hg' := congrArg (·.left) hg
      obtain rfl | hij := eq_or_ne i j
      · have : gi = gj := MorphismProperty.Over.Hom.ext ((cancel_mono (Z i).ι).1 hg')
        rw [this]
      · have hd : Disjoint (Z i) (Z j) := by
          cases i <;> cases j
          exacts [(hij rfl).elim, h.disjoint.symm, h.disjoint, (hij rfl).elim]
        refine eq_of_isEmpty F V ⟨fun v ↦ Set.disjoint_left.1
          (TopologicalSpace.Opens.coe_disjoint.2 hd) (gi.left v).2 ?_⟩ _ _
        have hv : (gi.left v).1 = (gj.left v).1 := congrArg (fun k ↦ k v) hg'
        rw [hv]
        exact (gj.left v).2
  exact ⟨b, hb true, hb false⟩

/-- Sections that agree on an open subscheme have the same germs there. -/
lemma toPresheafFiber_eq_of_etaleOpen {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {x : Spec (.of Ω) ⟶ X} (z : (pointSmallEtale x).fiber.obj U) (W : U.left.Opens)
    (hz : z.left (default : Spec (.of Ω)) ∈ W) {a b : F.obj.obj (op U)}
    (h : F.obj.map (etaleOpen.ι U W).op a = F.obj.map (etaleOpen.ι U W).op b) :
    (pointSmallEtale x).toPresheafFiber U z F.obj a =
      (pointSmallEtale x).toPresheafFiber U z F.obj b := by
  let z₀ : Spec (.of Ω) ⟶ U.left := z.left
  have hz₀ : Set.range z₀ ⊆ Set.range W.ι := by
    rintro _ ⟨t, rfl⟩
    rw [Subsingleton.elim t default]
    exact ⟨⟨_, hz⟩, rfl⟩
  let k : Spec (.of Ω) ⟶ W.toScheme := IsOpenImmersion.lift W.ι z₀ hz₀
  have hk : k ≫ W.ι = z₀ := IsOpenImmersion.lift_fac _ _ _
  have hk' : k ≫ W.ι ≫ U.hom = x :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.hom) hk).trans (Over.w z))
  let z' : (pointSmallEtale x).fiber.obj (etaleOpen U W) := Over.homMk k hk'
  have hz' : (pointSmallEtale x).fiber.map (etaleOpen.ι U W) z' = z := Over.OverMorphism.ext hk
  exact ((pointSmallEtale x).toPresheafFiber_eq_iff' U z a b).2 ⟨_, etaleOpen.ι U W, z', hz', h⟩

end ComplementaryLemmas
