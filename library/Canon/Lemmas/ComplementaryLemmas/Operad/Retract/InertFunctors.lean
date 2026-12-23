import Canon.AlgebraicTopology.Quasicategory.Algebra.Associative
import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.AlgebraicTopology.Quasicategory.Operad.Monoidal
import Canon.Lemmas.ComplementaryLemmas.Operad.Retract
import Canon.Lemmas.Links3.InfinityCat.OverMaps
import Canon.Lemmas.SSet.NerveCocartesianEdge
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Inert functors to the product of the associative operad with a category

Let `N` be the nerve of the category with objects `0` and `X`. Every morphism of the associative
operad to its object without places is inert, and the category has no isomorphisms but identities.
So an inert functor from the operad to its product with `N`, over the operad, is constant, and these
functors form a copy of `N`. The category underlying the product is `N` too.

## Main results

* `ComplementaryLemmas.Retract.isIso_eval`: the inert functors.
* `ComplementaryLemmas.Retract.isIso_underlying`: the underlying category.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace ComplementaryLemmas.Retract

section Families

/-- The object of the associative operad with `n` places. -/
abbrev places (n : ℕ) : Assoc := n

variable {K : SSet.{0}} (h : assNerve.{0} ⊗ K ⟶ nerve Obj) {a b c : Assoc}

/-- The value of a family of functors on a morphism and an edge. -/
def familyValue (f : a ⟶ b) (α : K _⦋1⦌) : Bool :=
  value (h.app _ ((ULift.up (ComposableArrows.mk₁ f), α) : (assNerve.{0} ⊗ K : SSet.{0}) _⦋1⦌))

/-- The value of a family on a composite and the long edge of a triangle. -/
theorem familyValue_triangle (f : a ⟶ b) (g : b ⟶ c) (τ : K _⦋2⦌) :
    familyValue h (f ≫ g) (K.δ 1 τ) =
      (familyValue h f (K.δ 2 τ) && familyValue h g (K.δ 0 τ)) := by
  let z : (assNerve.{0} ⊗ K : SSet.{0}) _⦋2⦌ := (ULift.up (ComposableArrows.mk₂ f g), τ)
  have hn (i : Fin 3) : h.app _ ((assNerve.{0} ⊗ K : SSet.{0}).δ i z) =
      (nerve Obj).δ i (h.app _ z) := SSet.δ_naturality_apply h i z
  have e := value_δ_one (h.app _ z)
  rw [← hn, ← hn, ← hn] at e
  have h₀ := nerve.δ₀_mk₂_eq f g
  have h₁ := nerve.δ₁_mk₂_eq f g
  have h₂ := nerve.δ₂_mk₂_eq f g
  unfold familyValue
  rw [← h₀, ← h₁, ← h₂]
  exact e

/-- The value of a family on a composite whose first part stays at the source of an edge. -/
theorem familyValue_comp_left (f : a ⟶ b) (g : b ⟶ c) (α : K _⦋1⦌) :
    familyValue h (f ≫ g) α =
      (familyValue h f (K.σ 0 (K.δ 1 α)) && familyValue h g α) := by
  have e := familyValue_triangle h f g (K.σ 0 α)
  rwa [show K.δ 1 (K.σ 0 α) = α from SSet.δ_comp_σ_succ_apply 0 α,
    show K.δ 0 (K.σ 0 α) = α from SSet.δ_comp_σ_self_apply 0 α,
    show K.δ 2 (K.σ 0 α) = K.σ 0 (K.δ 1 α) from
      SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) α] at e

/-- The value of a family on a composite whose second part stays at the target of an edge. -/
theorem familyValue_comp_right (f : a ⟶ b) (g : b ⟶ c) (α : K _⦋1⦌) :
    familyValue h (f ≫ g) α =
      (familyValue h f α && familyValue h g (K.σ 0 (K.δ 0 α))) := by
  have e := familyValue_triangle h f g (K.σ 1 α)
  rwa [show K.δ 1 (K.σ 1 α) = α from SSet.δ_comp_σ_self_apply 1 α,
    show K.δ 2 (K.σ 1 α) = α from SSet.δ_comp_σ_succ_apply 1 α,
    show K.δ 0 (K.σ 1 α) = K.σ 0 (K.δ 0 α) from
      SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) α] at e

/-- There is one morphism to the object of the associative operad without places. -/
theorem assoc_hom_zero_ext (f g : b ⟶ places 0) : f = g := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun _ => ?_)))
    (funext fun j => j.elim0)
  exact Subsingleton.elim (α := Option (Fin 0)) _ _

/-- The morphism to the object of the associative operad without places. -/
def toZero (b : Assoc) : b ⟶ places 0 :=
  ⟨FinPointed.ofPartial fun _ => none, fun j => j.elim0, fun j => j.elim0, fun _ j => j.elim0⟩

/-- The morphism from the object of the associative operad without places. -/
def fromZero (b : Assoc) : places 0 ⟶ b :=
  ⟨FinPointed.ofPartial fun _ => none, fun _ => [], fun _ => List.nodup_nil, fun i => i.elim0⟩

/-- A family of functors that send the morphisms to the object without places to identities is
constant. -/
theorem familyValue_eq (hz : ∀ (b : Assoc) (v : K _⦋0⦌),
      familyValue h (toZero b) (K.σ 0 v) = familyValue h (𝟙 b) (K.σ 0 v))
    (f : a ⟶ b) (α : K _⦋1⦌) :
    familyValue h f α = familyValue h (𝟙 (places 0)) α := by
  have h₁ : familyValue h f α = familyValue h (toZero a) α := by
    rw [assoc_hom_zero_ext (toZero a) (f ≫ toZero b), familyValue_comp_right, hz,
      ← familyValue_comp_right, Category.comp_id]
  have h₂ := familyValue_comp_left h (toZero a) (𝟙 _) α
  have h₃ := familyValue_comp_left h (𝟙 (places 0)) (𝟙 _) α
  have h₄ := familyValue_comp_left h (fromZero a) (toZero a) (K.σ 0 (K.δ 1 α))
  rw [assoc_hom_zero_ext (fromZero a ≫ toZero a) (𝟙 _)] at h₄
  rw [Category.comp_id] at h₂ h₃
  rw [h₁, h₂]
  revert h₃ h₄
  generalize familyValue h (𝟙 (places 0)) α = x
  generalize familyValue h (toZero a) (K.σ 0 (K.δ 1 α)) = y
  generalize familyValue h (𝟙 (places 0)) (K.σ 0 (K.δ 1 α)) = z
  revert x y z
  generalize familyValue h (fromZero a) (K.σ 0 (K.δ 1 (K.σ 0 (K.δ 1 α)))) = w
  revert w
  decide

/-- The value of the source of an edge of a family. -/
theorem value_source (f : a ⟶ b) (α : K _⦋1⦌) :
    value ((nerve Obj).σ 0 ((nerve Obj).δ 1 (h.app _
      ((ULift.up (ComposableArrows.mk₁ f), α) : (assNerve.{0} ⊗ K : SSet.{0}) _⦋1⦌)))) =
        familyValue h (𝟙 a) (K.σ 0 (K.δ 1 α)) := by
  let z : (assNerve.{0} ⊗ K : SSet.{0}) _⦋1⦌ := (ULift.up (ComposableArrows.mk₁ f), α)
  refine (congrArg value ((congrArg ((nerve Obj).σ 0) (SSet.δ_naturality_apply h 1 z).symm).trans
    (SSet.σ_naturality_apply h 0 _).symm)).trans ?_
  refine congrArg (fun z => value (h.app _
    ((z, K.σ 0 (K.δ 1 α)) : (assNerve.{0} ⊗ K : SSet.{0}) _⦋1⦌))) (congrArg ULift.up ?_)
  have e : (nerve Assoc).δ 1 (ComposableArrows.mk₁ f) = ComposableArrows.mk₀ a :=
    ComposableArrows.ext₀ rfl
  exact (congrArg ((nerve Assoc).σ 0) e).trans (nerve.σ₀_mk₀_eq a)

/-- The value of a family at an object. -/
theorem familyValue_id (n : ℕ) (α : K _⦋1⦌) : familyValue h (𝟙 (places n)) α =
    value ((lift (SSet.const (assVertex n)) (𝟙 K) ≫ h).app _ α) := by
  refine congrArg (fun z => value (h.app _ ((z, α) : (assNerve.{0} ⊗ K : SSet.{0}) _⦋1⦌)))
    (congrArg ULift.up ?_)
  exact (nerve.σ₀_mk₀_eq (places n)).symm

end Families

/-- In a product the second part of an edge that is coCartesian over a map out of the first factor
is the first edge of a triangle with any given long edge. -/
theorem exists_triangle_of_isCocartesianEdge {A N S : SSet.{u}} (p : A ⟶ S)
    (e : (A ⊗ N : SSet.{u}) _⦋1⦌) (he : IsCocartesianEdge (fst A N ≫ p) e) (g : N _⦋1⦌)
    (hg : N.δ 1 e.2 = N.δ 1 g) : ∃ t : N _⦋2⦌, N.δ 2 t = e.2 ∧ N.δ 1 t = g := by
  let α : Δ[2] ⟶ A := SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ SSet.yonedaEquiv.symm e.1
  let β : (Λ[2, 0] : SSet.{u}) ⟶ N := horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm e.2)
    (SSet.yonedaEquiv.symm g) (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      exact congrArg _ hg)
  have h01 : horn₂₀.ι₀₁.{u} ≫ Λ[2, 0].ι ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) = 𝟙 _ := by
    rw [horn.ι_ι_assoc, CosimplicialObject.δ]
    erw [← Functor.map_comp]
    rw [← SSet.stdSimplex.map_id]
    congr 1
    ext i : 3
    fin_cases i <;> rfl
  have hedge : horn.edge.{u} 2 0 0 1 (Fin.zero_le _) (by decide) = SSet.yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  obtain ⟨⟨l, hl, -⟩⟩ := he 0 (lift (Λ[2, 0].ι ≫ α) β) (α ≫ p) (by
    have h : horn₂₀.ι₀₁ ≫ Λ[2, 0].ι ≫ α = SSet.yonedaEquiv.symm e.1 := by
      rw [← Category.assoc, ← Category.assoc, Category.assoc horn₂₀.ι₀₁, h01, Category.id_comp]
    rw [hedge, ← SSet.yonedaEquiv_comp, comp_lift, horn₂₀.isPushout.inl_desc, h]
    exact Prod.ext (SSet.yonedaEquiv.apply_symm_apply e.1) (SSet.yonedaEquiv.apply_symm_apply e.2))
    ⟨by rw [lift_fst_assoc, Category.assoc]⟩
  have hl' : Λ[2, 0].ι ≫ l ≫ snd A N = β := by rw [← Category.assoc, hl, lift_snd]
  refine ⟨SSet.yonedaEquiv (l ≫ snd A N), ?_, ?_⟩
  · have h := congrArg (fun k => SSet.yonedaEquiv (horn₂₀.ι₀₁ ≫ k)) hl'
    rw [horn₂₀.isPushout.inl_desc, Equiv.apply_symm_apply, horn.ι_ι_assoc] at h
    exact (SSet.yonedaEquiv_naturality _ _).trans h
  · have h := congrArg (fun k => SSet.yonedaEquiv (horn₂₀.ι₀₂ ≫ k)) hl'
    rw [horn₂₀.isPushout.inr_desc, Equiv.apply_symm_apply, horn.ι_ι_assoc] at h
    exact (SSet.yonedaEquiv_naturality _ _).trans h

/-- A morphism of the associative operad whose source has at most one place is determined by its map
of finite pointed sets. -/
theorem assHom_ext {m n : ℕ} [Subsingleton (Fin m)] {f g : Ass.Hom m n}
    (h : f.toFinPointed = g.toFinPointed) : f = g := by
  refine Ass.Hom.ext h (funext fun j => ?_)
  have hm (i : Fin m) : i ∈ f.fibre j ↔ i ∈ g.fibre j := by rw [f.mem_fibre, g.mem_fibre, h]
  have hp : (f.fibre j).Perm (g.fibre j) :=
    (List.perm_ext_iff_of_nodup (f.nodup j) (g.nodup j)).2 hm
  exact List.ext_getElem hp.length_eq fun _ _ _ => Subsingleton.elim _ _

/-- The morphisms to the object of the associative operad without places are inert. -/
theorem isInertOver_toZero (b : Assoc) :
    IsInertOver assProj.{u} (ULift.up (ComposableArrows.mk₁ (toZero b))) := by
  refine ⟨fun j => j.elim0, isCocartesianEdge_uliftFunctor_nerveMap Ass.toFinPointed (toZero b)
    fun z g w hw => ?_⟩
  have hw₀ (k : (FinPointed.of 0 : FinPointed) ⟶ FinPointed.of z) : k = w :=
    InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => by
      obtain rfl : x = none := Subsingleton.elim (α := Option (Fin 0)) _ _
      exact k.hom.map_point.trans w.hom.map_point.symm))
  have hg : toZero b ≫ fromZero z = g := by
    have hp : (toZero b ≫ fromZero z).toFinPointed = g.toFinPointed :=
      (congrArg ((toZero b).toFinPointed ≫ ·) (hw₀ _)).trans hw
    refine Ass.Hom.ext hp (funext fun k => ?_)
    refine Eq.symm (List.eq_nil_iff_forall_not_mem.2 fun i hi => ?_)
    have hi' := (g.mem_fibre i k).1 hi
    rw [← hp] at hi'
    exact List.not_mem_nil (((toZero b ≫ fromZero z).mem_fibre i k).2 hi')
  exact ⟨fromZero z, ⟨hw₀ _, hg⟩, fun h' hh' => assHom_ext (m := 0) (hh'.1.trans (hw₀ _).symm)⟩

/-- An edge of a product with the nerve is coCartesian when its first part is coCartesian and its
second part is degenerate. -/
theorem isCocartesianEdge_degenerate {A S : SSet.{0}} (p : A ⟶ S) {e : A _⦋1⦌}
    (he : IsCocartesianEdge p e) (x : (nerve Obj) _⦋0⦌) :
    IsCocartesianEdge (fst A (nerve Obj) ≫ p)
      ((e, (nerve Obj).σ 0 x) : (A ⊗ nerve Obj : SSet.{0}) _⦋1⦌) := by
  refine fun n σ τ hσ sq => ?_
  obtain ⟨⟨l₁, hl₁, hl₁'⟩⟩ := he n (σ ≫ fst _ _) τ (congrArg Prod.fst hσ)
    ⟨by rw [Category.assoc]; exact sq.w⟩
  obtain ⟨l₂, hl₂, -⟩ := InfinityCat.exists_lift_horn_zero_of_isCoCartesian
    ((CategoryTheory.Functor.const Obj).obj (⟨⟨⟩⟩ : Discrete PUnit.{1})) (𝟙 (x.obj 0))
    (fun z g w _ => ⟨g, ⟨Subsingleton.elim _ _, Category.id_comp g⟩,
      fun h' hh' => (Category.id_comp h').symm.trans hh'.2⟩) n (σ ≫ snd _ _)
    (SSet.const (nerveEquiv.symm ⟨⟨⟩⟩))
    (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun y =>
      nerve.ext_of_isThin (funext fun _ => Subsingleton.elim _ _)) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega)) ((congrArg Prod.snd hσ).trans (by
          obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
          exact nerve.σ₀_mk₀_eq x))
  exact ⟨⟨lift l₁ l₂, CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, lift_fst]; exact hl₁) (by rw [Category.assoc, lift_snd]; exact hl₂),
    by rw [← Category.assoc, lift_fst]; exact hl₁'⟩⟩

/-- An edge of the product of the associative operad with the nerve is inert when its first part is
inert and its second part is degenerate. -/
theorem isInertOver_degenerate {e : assNerve.{0} _⦋1⦌} (he : IsInertOver assProj e)
    (x : (nerve Obj) _⦋0⦌) : IsInertOver (fst assNerve.{0} (nerve Obj) ≫ assProj)
      ((e, (nerve Obj).σ 0 x) : (assNerve.{0} ⊗ nerve Obj : SSet.{0}) _⦋1⦌) :=
  ⟨he.1, isCocartesianEdge_degenerate _ he.2 x⟩

open Published3

/-- The inert functors from the associative operad to its product with the nerve, over the
operad. -/
abbrev inertFunctors :
    (relativeFunctorSpace (𝟙 assNerve.{0}) (fst assNerve.{0} (nerve Obj))).Subcomplex :=
  edgePreservingFunctors _ _ (IsInertOver assProj)
    (IsInertOver (fst assNerve.{0} (nerve Obj) ≫ assProj))

/-- A family of inert functors sends the morphisms to the object without places to identities. -/
theorem familyValue_toZero {n : SimplexCategory}
    {w : (relativeFunctorSpace (𝟙 assNerve.{0}) (fst assNerve.{0} (nerve Obj))).obj (op n)}
    (hw : w ∈ inertFunctors.obj (op n)) (b : Assoc)
    (v : (SSet.stdSimplex.obj n : SSet.{0}) _⦋0⦌) :
    familyValue (OverMaps.toMap w ≫ snd _ _) (toZero b) ((SSet.stdSimplex.obj n).σ 0 v) =
      familyValue (OverMaps.toMap w ≫ snd _ _) (𝟙 b) ((SSet.stdSimplex.obj n).σ 0 v) := by
  have hi := (OverMaps.mem_edgePreservingFunctors_iff w).1 hw v _ (isInertOver_toZero b)
  have h := familyValue_comp_left (OverMaps.toMap w ≫ snd _ _) (𝟙 b) (toZero b)
    ((SSet.stdSimplex.obj n).σ 0 v)
  obtain ⟨t, ht₂, ht₁⟩ := exists_triangle_of_isCocartesianEdge assProj _ hi.2 ((nerve Obj).σ 0
    ((nerve Obj).δ 1 _)) (SSet.δ_comp_σ_succ_apply 0 _).symm
  have ht := value_δ_one t
  have hs := value_source (OverMaps.toMap w ≫ snd _ _) (toZero b)
    ((SSet.stdSimplex.obj n).σ 0 v)
  have hv : (SSet.stdSimplex.obj n : SSet.{0}).δ 1 ((SSet.stdSimplex.obj n).σ 0 v) = v :=
    SSet.δ_comp_σ_succ_apply 0 v
  rw [hv] at h hs
  rw [ht₂, ht₁] at ht
  replace ht := hs.symm.trans ht
  rw [Category.id_comp] at h
  change _ = (familyValue (OverMaps.toMap w ≫ snd _ _) (toZero b)
    ((SSet.stdSimplex.obj n).σ 0 v) && _) at ht
  revert h ht
  generalize familyValue (OverMaps.toMap w ≫ snd _ _) (toZero b)
    ((SSet.stdSimplex.obj n).σ 0 v) = x
  generalize familyValue (OverMaps.toMap w ≫ snd _ _) (𝟙 b)
    ((SSet.stdSimplex.obj n).σ 0 v) = y
  generalize value ((nerve Obj).δ 0 t) = z
  revert x y z
  decide

/-- Two families of inert functors that agree at the place of the operad are equal. -/
theorem toMap_eq_of_eq {n : SimplexCategory}
    {w w' : (relativeFunctorSpace (𝟙 assNerve.{0}) (fst assNerve.{0} (nerve Obj))).obj (op n)}
    (hw : w ∈ inertFunctors.obj (op n)) (hw' : w' ∈ inertFunctors.obj (op n))
    (h : lift (SSet.const (assVertex 1)) (𝟙 _) ≫ OverMaps.toMap w ≫ snd _ _ =
      lift (SSet.const (assVertex 1)) (𝟙 _) ≫ OverMaps.toMap w' ≫ snd _ _) : w = w' := by
  have key : OverMaps.toMap w ≫ snd _ _ = OverMaps.toMap w' ≫ snd _ _ := by
    refine hom_ext_value fun ⟨⟨e⟩, α⟩ => ?_
    obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have h₁ {a b : Assoc} (f : a ⟶ b) := familyValue_eq _ (familyValue_toZero hw) f α
    have h₂ {a b : Assoc} (f : a ⟶ b) := familyValue_eq _ (familyValue_toZero hw') f α
    refine ((h₁ f).trans (h₁ (𝟙 (places 1))).symm).trans
      (Eq.trans ?_ ((h₂ f).trans (h₂ (𝟙 (places 1))).symm).symm)
    rw [familyValue_id, familyValue_id, h]
  refine (OverMaps.equiv _ _ n).injective (Subtype.ext
    (CartesianMonoidalCategory.hom_ext _ _ ?_ key))
  exact (OverMaps.toMap_comp w).trans (OverMaps.toMap_comp w').symm

/-- Evaluation of a family of maps at a vertex. -/
theorem comp_evalAt {K X C : SSet.{u}} (g : X ⟶ (ihom K).obj C) (k : K _⦋0⦌) :
    g ≫ evalAt C k = lift (SSet.const k) (𝟙 X) ≫ uncurry g := by
  rw [evalAt, ← Category.assoc, comp_lift, comp_const, Category.comp_id, uncurry_eq,
    ← Category.assoc, lift_whiskerLeft, Category.id_comp]

/-- The value of a family of functors at the place of the operad. -/
theorem eval_app {n : SimplexCategory}
    (w : (relativeFunctorSpace (𝟙 assNerve.{0}) (fst assNerve.{0} (nerve Obj))).obj (op n)) :
    (pullback.fst _ _ ≫ evalAt _ (assVertex 1) ≫ snd _ _ :
      relativeFunctorSpace (𝟙 assNerve.{0}) (fst assNerve.{0} (nerve Obj)) ⟶ nerve Obj).app _ w =
        SSet.yonedaEquiv (lift (SSet.const (assVertex 1)) (𝟙 _) ≫ OverMaps.toMap w ≫ snd _ _) := by
  have h := comp_evalAt (SSet.yonedaEquiv.symm w ≫ pullback.fst _ _) (assVertex 1)
  rw [← Category.assoc (lift _ _), OverMaps.toMap, ← h]
  exact (congrArg ((pullback.fst _ _ ≫ evalAt _ (assVertex 1) ≫ snd _ _ :
    relativeFunctorSpace (𝟙 assNerve.{0}) (fst assNerve.{0} (nerve Obj)) ⟶ nerve Obj).app (op n))
      (Equiv.apply_symm_apply SSet.yonedaEquiv w)).symm

/-- An inert functor from the associative operad to its product with the nerve is constant, so it is
determined by its value. -/
theorem isIso_eval (r : assNerve.{0} ⟶ finPointedNerve.{0}) (hr : r = assProj) :
    IsIso ((edgePreservingFunctors (𝟙 assNerve.{0}) (fst assNerve.{0} (nerve Obj))
      (IsInertOver r) (IsInertOver (fst assNerve.{0} (nerve Obj) ≫ assProj))).ι ≫
        pullback.fst _ _ ≫ evalAt _ (assVertex 1) ≫ snd _ _) := by
  subst hr
  have (n : SimplexCategoryᵒᵖ) : IsIso ((inertFunctors.ι ≫
      (pullback.fst _ _ ≫ evalAt _ (assVertex 1) ≫ snd _ _ :
        relativeFunctorSpace (𝟙 assNerve.{0}) (fst assNerve.{0} (nerve Obj)) ⟶
          nerve Obj)).app n) := by
    rw [isIso_iff_bijective]
    refine ⟨fun w w' h => Subtype.ext (toMap_eq_of_eq w.2 w'.2 (SSet.yonedaEquiv.injective
      ((eval_app w.1).symm.trans (h.trans (eval_app w'.1))))), fun t => ?_⟩
    let w := (OverMaps.equiv (𝟙 assNerve.{0}) (fst assNerve.{0} (nerve Obj)) n.unop).symm
      ⟨lift (fst _ _) (snd _ _ ≫ SSet.yonedaEquiv.symm t), by rw [lift_fst, Category.comp_id]⟩
    have hw : OverMaps.toMap w = lift (fst _ _) (snd _ _ ≫ SSet.yonedaEquiv.symm t) :=
      congrArg Subtype.val (Equiv.apply_symm_apply (OverMaps.equiv _ _ n.unop) _)
    refine ⟨⟨w, (OverMaps.mem_edgePreservingFunctors_iff w).2 fun v e he => ?_⟩,
      (eval_app w).trans ?_⟩
    · rw [hw]
      exact (congrArg (fun z => IsInertOver (fst assNerve.{0} (nerve Obj) ≫ assProj)
        ((e, z) : (assNerve.{0} ⊗ nerve Obj : SSet.{0}) _⦋1⦌))
          (SSet.σ_naturality_apply (SSet.yonedaEquiv.symm t) 0 v)).mpr
            (isInertOver_degenerate he _)
    · rw [hw, lift_snd, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  exact NatIso.isIso_of_isIso_app _

/-- A functor to the associative operad whose values have at most one place is determined by its
functor to the finite pointed sets. -/
theorem assoc_functor_ext {J : Type*} [Category J] {F G : J ⥤ Assoc}
    (h : F ⋙ Ass.toFinPointed = G ⋙ Ass.toFinPointed)
    (hF : ∀ i, Subsingleton (Fin (F.obj i))) : F = G := by
  have ho (i : J) : F.obj i = G.obj i := congrArg (fun K : J ⥤ FinPointed => K.obj i) h
  refine CategoryTheory.Functor.hext ho fun i j φ => ?_
  have key : ∀ {a b a' b' : ℕ} (k : Ass.Hom a b) (k' : Ass.Hom a' b'), a = a' → b = b' →
      Subsingleton (Fin a) → HEq k.toFinPointed k'.toFinPointed → HEq k k' := by
    rintro a b _ _ k k' rfl rfl ha hk
    exact heq_of_eq (assHom_ext (eq_of_heq hk))
  exact key _ _ (ho i) (ho j) (hF i) (CategoryTheory.Functor.hcongr_hom h φ)

/-- The associative operad has one colour. -/
theorem eq_const_of_comp_assProj {T : SSet.{u}} (k : T ⟶ assNerve.{u})
    (h : k ≫ assProj = SSet.const (finStarVertex 1)) : k = SSet.const (assVertex 1) := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine ULift.ext _ _ ?_
  have hx : (k.app n x).down ⋙ Ass.toFinPointed =
      ((SSet.const (assVertex 1) : T ⟶ assNerve.{u}).app n x).down ⋙ Ass.toFinPointed :=
    congrArg (fun g : T ⟶ finPointedNerve.{u} => (g.app n x).down) h
  refine assoc_functor_ext hx fun i => ?_
  have hi : (k.app n x).down.obj i = (1 : ℕ) :=
    congrArg (fun K : ComposableArrows FinPointed _ => K.obj i) hx
  rw [hi]
  infer_instance

/-- The category underlying the product of the associative operad with `N` is `N`. -/
theorem isIso_underlyingι_comp_snd (N : SSet.{u}) :
    IsIso (underlyingι (fst assNerve.{u} N ≫ assProj) ≫ snd _ _) := by
  have w : lift (SSet.const (assVertex 1)) (𝟙 N) ≫ fst assNerve.{u} N ≫ assProj =
      stdSimplex.isTerminalObj₀.from N ≫ SSet.const (X := Δ[0]) (finStarVertex 1) := by
    rw [lift_fst_assoc, comp_const, const_comp]
    rfl
  let ψ : N ⟶ underlyingCategory (fst assNerve.{u} N ≫ assProj) := pullback.lift _ _ w
  have hψ : ψ ≫ underlyingι (fst assNerve.{u} N ≫ assProj) =
      lift (SSet.const (assVertex 1)) (𝟙 N) := pullback.lift_fst _ _ _
  have h₁ : underlyingι (fst assNerve.{u} N ≫ assProj) ≫ fst _ _ = SSet.const (assVertex 1) :=
    eq_const_of_comp_assProj _ (by rw [Category.assoc, pullback.condition, comp_const])
  refine ⟨ψ, pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _), ?_⟩
  · change ((underlyingι _ ≫ snd _ _) ≫ ψ) ≫ underlyingι _ = 𝟙 _ ≫ underlyingι _
    rw [Category.assoc, hψ, comp_lift, comp_const, Category.comp_id, Category.id_comp, ← h₁,
      ← comp_lift, lift_fst_snd, Category.comp_id]
  · rw [← Category.assoc, hψ, lift_snd]

/-- The category underlying the product of the associative operad with the nerve is the nerve. -/
theorem isIso_underlying :
    IsIso (underlyingι (fst assNerve.{0} (nerve Obj) ≫ assProj) ≫ snd _ _) :=
  isIso_underlyingι_comp_snd _

end ComplementaryLemmas.Retract
