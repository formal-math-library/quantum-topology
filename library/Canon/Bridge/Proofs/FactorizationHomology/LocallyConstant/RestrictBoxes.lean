/-
Edges of families of opens that forget members or are bijective on indices.
-/
import Canon.Bridge.Proofs.FactorizationHomology.LocallyConstant.InertEdges
import Canon.Bridge.Proofs.InfinityCat.LocalizationOverNerve
import Canon.Bridge.Proofs.InfinityCat.Segal.FibreInvertible
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct
import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase

/-!
# Inert and invertible edges of families of opens

An algebra over the operad of opens sends a morphism of families that is a bijection on indices
to an invertible edge as soon as it inverts the inclusions of the members.  An inert edge of
families of boxes is read as an inert edge of families of opens.

## Main results

* `FactorizationHomology.OpenFam.isCoCartesianEdge_of_keeps`
* `FactorizationHomology.isInertEdgeOver_boxTupleToOpens`
* `FactorizationHomology.isInvertibleEdge_app_of_members`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory MonoidalClosed TopologicalSpace Opposite
open InfinityCat

noncomputable section

namespace FactorizationHomology

namespace OpenFam

variable {X : Type u} [TopologicalSpace X]

/-- A morphism of families of opens that forgets some members and keeps the others is
coCartesian. -/
theorem isCoCartesianEdge_of_keeps {U V : OpenFam X} (f : U ⟶ V) (i : Fin V.card → Fin U.card)
    (hi : ∀ j, f.1 (i j) = some j) (hmem : ∀ j, V.mem j = U.mem (i j)) :
    IsCoCartesianEdge (proj X) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (index X) f).2 fun W g w hw => ?_
  change (fun a => (f.1 a).bind w) = g.1 at hw
  have hg : ∀ j, g.1 (i j) = w j := fun j => by
    rw [← hw]
    show (f.1 (i j)).bind w = w j
    rw [hi]
    rfl
  refine ⟨⟨w, fun j b hb => ?_, fun j k b hb hb' hne => ?_⟩,
    ⟨rfl, Subtype.ext hw⟩, fun h hh => Subtype.ext hh.1⟩
  · rw [hmem]
    exact g.2.1 (i j) b ((hg j).trans hb)
  · rw [hmem, hmem]
    refine g.2.2 (i j) (i k) b ((hg j).trans hb) ((hg k).trans hb') fun e => hne ?_
    exact Option.some_injective _ ((hi j).symm.trans ((congrArg f.1 e).trans (hi k)))

/-- A morphism that forgets some members and keeps the others is inert. -/
theorem isInertEdgeOver_of_keeps {U V : OpenFam X} (f : U ⟶ V)
    (hf : FinPtd.IsInert ((index X).map f)) (hmem : ∀ a b, f.1 a = some b → V.mem b = U.mem a) :
    IsInertEdgeOver (proj X) (ComposableArrows.mk₁ f) := by
  refine ⟨hf, ?_⟩
  have hf' : ∀ j : Fin V.card, ∃! i : Fin U.card, f.1 i = some j := hf
  choose i hi _ using hf'
  exact isCoCartesianEdge_of_keeps f i hi fun j => hmem _ _ (hi j)

/-- The morphism that keeps one member of a family. -/
def toMember (V : OpenFam X) (b : Fin V.card) : V ⟶ single.obj (V.mem b) :=
  ⟨FinPtd.rho.{u} V.card b, fun k c hk => by
      by_cases h : k = b
      · exact le_of_eq (congrArg V.mem h)
      · exact absurd ((if_neg h).symm.trans hk) (Option.some_ne_none c).symm,
    fun k l c hk hl hne => by
      by_cases h : k = b
      · by_cases h' : l = b
        · exact absurd (h.trans h'.symm) hne
        · exact absurd ((if_neg h').symm.trans hl) (Option.some_ne_none c).symm
      · exact absurd ((if_neg h).symm.trans hk) (Option.some_ne_none c).symm⟩

/-- Keeping one member is inert. -/
theorem isInertEdgeOver_toMember (V : OpenFam X) (b : Fin V.card) :
    IsInertEdgeOver (proj X) (ComposableArrows.mk₁ (toMember V b)) := by
  refine isInertEdgeOver_of_keeps _ (fun c => ⟨b, (if_pos rfl).trans
    (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), fun k hk => ?_⟩) fun k c hk => ?_
  all_goals by_cases h : k = b
  · exact h
  · exact absurd ((if_neg h).symm.trans hk) (Option.some_ne_none c).symm
  · exact congrArg V.mem h.symm
  · exact absurd ((if_neg h).symm.trans hk) (Option.some_ne_none c).symm

end OpenFam

variable {n : ℕ}

/-- An inert edge of families of boxes is read as an inert edge of families of opens. -/
theorem isInertEdgeOver_boxTupleToOpens {d : (boxTuples.{u} n) _⦋1⦌}
    (hd : IsInertEdgeOver (boxTuplesProj.{u} n) d) :
    IsInertEdgeOver (OpenFam.proj _) ((boxTupleToOpens.{u} n).app _ d) := by
  obtain ⟨U, V, f, hf⟩ := ComposableArrows.mk₁_surjective d.down
  obtain ⟨d⟩ := d
  obtain rfl : d = ComposableArrows.mk₁ f := hf
  have he : (boxTupleToOpens.{u} n).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((BoxTuple.toOpenFam.{u} n).map f) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hinert : ∀ j : Fin V.card, ∃! i : Fin U.card, f.1 i = some j := hd.1
  choose i hi huniq using hinert
  let Z : BoxTuple n := ⟨V.card, fun j => U.box (i j)⟩
  let g : U ⟶ Z := ⟨f.1, fun a j h => le_of_eq (by rw [huniq j a h]),
    fun a a' j h h' hne => absurd ((huniq j a h).trans (huniq j a' h').symm) hne⟩
  obtain ⟨σ, h₂, h₁, hσ⟩ := hd.2.exists_two_simplex (boxTuplesEdge g)
    (congrArg ULift.up (ComposableArrows.ext₀ rfl))
    (ComposableArrows.mk₂ ((OpenFam.index _).map ((BoxTuple.toOpenFam.{u} n).map f))
      (𝟙 ((OpenFam.index _).obj ((BoxTuple.toOpenFam.{u} n).obj V))))
    ((nerve.δ₂_mk₂_eq _ _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm))
    ((nerve.δ₁_mk₂_eq _ _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)))
  have key : ∀ j, V.box j ≤ U.box (i j) := by
    intro j
    obtain ⟨σ⟩ := σ
    obtain ⟨A, B, E, p, q, rfl⟩ := ComposableArrows.mk₂_surjective σ
    obtain rfl : B = V :=
      congrArg (fun x : (boxTuples.{u} n) _⦋1⦌ => x.down.obj 1) h₂
    obtain rfl : E = Z :=
      congrArg (fun x : (boxTuples.{u} n) _⦋1⦌ => x.down.obj 1) h₁
    have h₀ := congr_arg_heq (fun x : ComposableArrows FinPtd.{u} 2 => x.map' 1 2) hσ
    have hq : q.1 = some := eq_of_heq h₀
    exact q.2.1 j j (congrFun hq j)
  rw [he]
  refine OpenFam.isInertEdgeOver_of_keeps _ (fun j => ⟨i j, hi j, huniq j⟩) fun a b h => ?_
  change f.1 a = some b at h
  show (V.box b).openSet = (U.box a).openSet
  rw [le_antisymm ((key b).trans_eq (congrArg U.box (huniq b a h).symm)) (f.2.1 a b h)]

variable {X : Type u} [TopologicalSpace X] {C : SymmetricMonoidalInfinityCategory.{u}}
  {A : nerve (OpenFam X) ⟶ C.total}

/-- The edge of a morphism of families of opens over the base is that of its map of indices. -/
theorem proj_app_app (hA : A ≫ C.proj = OpenFam.proj X) {m : SimplexCategoryᵒᵖ}
    (x : (nerve (OpenFam X)).obj m) :
    C.proj.app m (A.app m x) = (OpenFam.proj X).app m x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hA m) x

/-- An algebra over the operad of opens sends a bijection on indices to an invertible edge when
it inverts the inclusions of the members. -/
theorem isInvertibleEdge_app_of_members (hA : IsOperadMap (OpenFam.proj X) C.proj A)
    {U V : OpenFam X} (f : U ⟶ V) (e : Fin U.card ≃ Fin V.card)
    (he : ∀ a, f.1 a = some (e a))
    (h : ∀ a, IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌) (ComposableArrows.mk₁
      (OpenFam.single.map (homOfLE (f.2.1 a _ (he a)))))))) :
    IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) := by
  let q : C.total ⟶ nerve FinPtd.{u} := C.proj
  have hq : IsSymmetricMonoidal (show C.total ⟶ NFin.{u} from q) := C.isSymmetricMonoidal
  have hin : InnerFibration q := hq.isCoCartesianFibration.1
  have : Quasicategory C.total := SSet.quasicategory_of_innerFibration q
  let W : OpenFam X := ⟨V.card, fun b => U.mem (e.symm b)⟩
  let r : U ≅ W :=
    { hom := ⟨fun a => some (e a), fun a b hb => by
          obtain rfl := Option.some_injective _ hb
          exact le_of_eq (congrArg U.mem (e.symm_apply_apply a).symm),
        fun _ _ _ ha ha' hne =>
          absurd (e.injective (Option.some_injective _ (ha.trans ha'.symm))) hne⟩
      inv := ⟨fun b => some (e.symm b), fun a b hb => by
          obtain rfl := Option.some_injective _ hb
          exact le_rfl,
        fun _ _ _ ha ha' hne =>
          absurd (e.symm.injective (Option.some_injective _ (ha.trans ha'.symm))) hne⟩
      hom_inv_id := Subtype.ext (funext fun a => congrArg some (e.symm_apply_apply a))
      inv_hom_id := Subtype.ext (funext fun b => congrArg some (e.apply_symm_apply b)) }
  let g : W ⟶ V := ⟨some, fun a b hb => by
      obtain rfl := Option.some_injective _ hb
      exact f.2.1 (e.symm a) a ((he _).trans (congrArg some (e.apply_symm_apply a))),
    fun _ _ _ ha ha' hne => absurd (Option.some_injective _ (ha.trans ha'.symm)) hne⟩
  have hrg : r.hom ≫ g = f := Subtype.ext (funext fun a => (he a).symm)
  let s : (nerve (OpenFam X)) _⦋2⦌ := ComposableArrows.mk₂ r.hom g
  let T : C.total _⦋2⦌ := A.app _ s
  have hT : ∀ (j : Fin 3) (x : (nerve (OpenFam X)) _⦋1⦌),
      (nerve (OpenFam X)).δ j s = x → C.total.δ j T = A.app _ x := fun j x hx => by
    rw [← hx]
    exact (δ_naturality_apply A j s).symm
  have hW : ∀ {M : OpenFam X}, M.card = V.card →
      A.app (op ⦋0⦌) (ComposableArrows.mk₀ M) ∈ (fibre q (NFin.pt V.card)).obj _ := fun {M} hM => by
    refine (vertex_mem_fibre_iff _ _ _).2 ((proj_app_app hA.1 _).trans ?_)
    exact ComposableArrows.ext₀ (congrArg FinPtd.of hM)
  have hgm : A.app (op ⦋1⦌) (ComposableArrows.mk₁ g) ∈ (fibre q (NFin.pt V.card)).obj _ := by
    refine (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt.{u} V.card) _).2
      ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, Eq.trans ?_ (proj_app_app hA.1 _).symm⟩
    exact ComposableArrows.ext₁ rfl rfl (by rfl)
  have hg : IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌) (ComposableArrows.mk₁ g))) := by
    let e' : Edge (X := (fibre q (NFin.pt.{u} V.card) : SSet.{u}))
        ⟨_, hW (M := W) rfl⟩ ⟨_, hW (M := V) rfl⟩ :=
      Edge.mk ⟨_, hgm⟩ (Subtype.ext ((δ_naturality_apply A (n := 0) 1
          (ComposableArrows.mk₁ g)).symm.trans (congrArg (A.app _) (ComposableArrows.ext₀ rfl))))
        (Subtype.ext ((δ_naturality_apply A (n := 0) 0
          (ComposableArrows.mk₁ g)).symm.trans (congrArg (A.app _) (ComposableArrows.ext₀ rfl))))
    refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_of_forall_rho e' fun b => ?_).map
      (fibre q (NFin.pt.{u} V.card)).ι)
    · rfl
    let P := OpenFam.toMember V b
    let P' := OpenFam.toMember W b
    have hle : W.mem b ≤ V.mem b := g.2.1 b b rfl
    have hcomp : g ≫ P = P' ≫ OpenFam.single.map (homOfLE hle) := Subtype.ext (funext fun k => by
      show P.1 k = (P'.1 k).bind (fun j => some j)
      exact (Option.bind_fun_some _).symm)
    have hP := OpenFam.isInertEdgeOver_toMember V b
    have hP' := OpenFam.isInertEdgeOver_toMember W b
    have hinc : IsInvertibleEdge
        (Edge.mk' (A.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE hle))))) := by
      have key : ∀ a c, e a = c → ∀ hac : U.mem a ≤ V.mem c, IsInvertibleEdge (Edge.mk'
          (A.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE hac))))) := by
        rintro a _ rfl _
        exact h a
      exact key (e.symm b) b (e.apply_symm_apply b) hle
    let t : C.total _⦋2⦌ := A.app (op ⦋2⦌) (ComposableArrows.mk₂ g P)
    let t' : C.total _⦋2⦌ :=
      A.app (op ⦋2⦌) (ComposableArrows.mk₂ P' (OpenFam.single.map (homOfLE hle)))
    have d1 : C.total.δ 1 t = C.total.δ 1 t' :=
      (δ_naturality_apply A (n := 1) 1 _).symm.trans ((congrArg (A.app _)
        (((nerve.δ₁_mk₂_eq g P).trans (congrArg ComposableArrows.mk₁ hcomp)).trans
          (nerve.δ₁_mk₂_eq P' _).symm)).trans (δ_naturality_apply A (n := 1) 1 _))
    have d0 : C.total.δ 0 t = A.app (op ⦋1⦌) (ComposableArrows.mk₁ P) :=
      (δ_naturality_apply A (n := 1) 0 _).symm.trans
        (congrArg (A.app _) (nerve.δ₀_mk₂_eq g P))
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · exact (δ_naturality_apply A (n := 1) 2 _).symm.trans
        (congrArg (A.app _) (nerve.δ₂_mk₂_eq g P))
    · rw [d0]
      exact (hA.2 _ hP).2
    · rw [d0]
      refine (proj_app_app hA.1 _).trans ?_
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · rw [d1]
      refine IsCoCartesianEdge.comp_triangle hin t' ?_ ?_
      · rw [show C.total.δ 2 t' = A.app (op ⦋1⦌) (ComposableArrows.mk₁ P') from
          (δ_naturality_apply A (n := 1) 2 _).symm.trans
            (congrArg (A.app _) (nerve.δ₂_mk₂_eq P' _))]
        exact (hA.2 _ hP').2
      · rw [show C.total.δ 0 t' = A.app (op ⦋1⦌)
            (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE hle))) from
          (δ_naturality_apply A (n := 1) 0 _).symm.trans
            (congrArg (A.app _) (nerve.δ₀_mk₂_eq P' _))]
        exact isCoCartesianEdge_of_isInvertibleEdge hin _ ((isInvertibleEdge_iff_edge _).1 hinc)
  have hr : IsInvertibleEdge (Edge.mk' (A.app (op ⦋1⦌) (ComposableArrows.mk₁ r.hom))) :=
    have : IsIso r.hom := r.isIso_hom
    isInvertibleEdge_of_edge_eq (f := (nerve.edgeMk r.hom).map A) rfl
      (((isInvertibleEdge_iff_edge _).2 (isInvertibleEdge_nerve_mk₁ r.hom)).map A)
  rw [isInvertibleEdge_iff_isEquivalenceEdge] at hg hr ⊢
  have h₁ := (Canon.isEquivalenceEdge_triangle T (SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
    (hT 0 _ (nerve.δ₀_mk₂_eq _ _)).symm hg)).1
      (SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
        (hT 2 _ (nerve.δ₂_mk₂_eq _ _)).symm hr)
  exact SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
    (hT 1 _ ((nerve.δ₁_mk₂_eq _ _).trans (congrArg ComposableArrows.mk₁ hrg))) h₁

end FactorizationHomology

end
