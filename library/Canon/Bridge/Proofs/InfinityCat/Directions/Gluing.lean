import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LeftTensored
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.HomotopyLifts
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.PathStart
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ProductColimits
import Canon.Lemmas.SatakeTheory.QuasicategoryFacts.Proofs.Equivalences

/-!
# Gluing equivalences along maps which lift invertible homotopies

A map lifts invertible homotopies when a homotopy downstairs which is invertible and constant on
a subobject, and a lift of its start, have a lift of the same kind.  In a pullback of
quasicategories along such a map `r : S₁ ⟶ S₀`, if `S₁` is equivalent to `S₀ × T` over `S₀` then
the pullback is equivalent to `S₂ × T` over `S₂`.

## Main results

* `SSet.isCategoricalEquivalence_of_hasHomotopyLifts`
* `SSet.isCategoricalEquivalence_of_isPullback`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {A B X Y Z S : SSet.{u}}

/-- A map with relative lifts up to invertible homotopy is a categorical equivalence. -/
theorem isCategoricalEquivalence_of_hasHomotopyLifts [Quasicategory X] [Quasicategory Y]
    {f : X ⟶ Y} (hf : HasHomotopyLifts f) : IsCategoricalEquivalence_o f := by
  have hs := rlp_pathStart f
  have : Quasicategory (pathSpace_o f) := quasicategory_of_rlp hs
  have hc : IsCategoricalEquivalence_o (constPath f) := by
    refine IsCategoricalEquivalence_o.of_comp (isCategoricalEquivalence_of_rlp hs) ?_
    rw [show constPath f ≫ pathStart f = 𝟙 X from
      NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun a ↦ rfl)]
    exact isCategoricalEquivalence_of_isIso _
  have := hc.comp (isCategoricalEquivalence_of_rlp (rlp_pathEnd hf))
  rwa [constPath_pathEnd] at this

/-- Products of two quasicategories are quasicategories. -/
theorem quasicategory_tensor [Quasicategory X] [Quasicategory Y] : Quasicategory (X ⊗ Y) where
  hornFilling' _ _ σ₀ h0 hn := by
    obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ fst _ _)
    obtain ⟨τ', hτ'⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ snd _ _)
    exact ⟨lift τ τ', CartesianMonoidalCategory.hom_ext _ _
      (by simpa using hτ) (by simpa using hτ')⟩

/-- Two maps from subcomplexes, out of cylinders, which agree where the subcomplexes meet glue. -/
theorem exists_cylinder_desc (P Q : S.Subcomplex) (f : Δ[1] ⊗ (P : SSet.{u}) ⟶ Y)
    (g : Δ[1] ⊗ (Q : SSet.{u}) ⟶ Y)
    (h : ∀ {m} (t : (Δ[1] : SSet.{u}).obj m) (x : S.obj m) (hP : x ∈ P.obj m) (hQ : x ∈ Q.obj m),
      f.app m (t, ⟨x, hP⟩) = g.app m (t, ⟨x, hQ⟩)) :
    ∃ k : Δ[1] ⊗ ((P ⊔ Q : S.Subcomplex) : SSet.{u}) ⟶ Y,
      (∀ {m} (t : (Δ[1] : SSet.{u}).obj m) (x : S.obj m) (hP : x ∈ P.obj m),
        k.app m (t, ⟨x, Or.inl hP⟩) = f.app m (t, ⟨x, hP⟩)) ∧
      ∀ {m} (t : (Δ[1] : SSet.{u}).obj m) (x : S.obj m) (hQ : x ∈ Q.obj m),
        k.app m (t, ⟨x, Or.inr hQ⟩) = g.app m (t, ⟨x, hQ⟩) := by
  classical
  let v : ∀ {m} (_ : (Δ[1] : SSet.{u}).obj m) (x : S.obj m),
      (x ∈ P.obj m ∨ x ∈ Q.obj m) → Y.obj m := fun {m} t x hx ↦
    if hP : x ∈ P.obj m then f.app m (t, ⟨x, hP⟩)
    else g.app m (t, ⟨x, hx.resolve_left hP⟩)
  have hf : ∀ {m} (t : (Δ[1] : SSet.{u}).obj m) (x : S.obj m) (hx) (hP : x ∈ P.obj m),
      v t x hx = f.app m (t, ⟨x, hP⟩) := fun t x hx hP ↦ dif_pos hP
  have hg : ∀ {m} (t : (Δ[1] : SSet.{u}).obj m) (x : S.obj m) (hx) (hQ : x ∈ Q.obj m),
      v t x hx = g.app m (t, ⟨x, hQ⟩) := fun {m} t x hx hQ ↦ by
    by_cases hP : x ∈ P.obj m
    · exact (hf t x hx hP).trans (h t x hP hQ)
    · exact dif_neg hP
  refine ⟨{ app := fun m ↦ ↾fun z ↦ v z.1 z.2.1 z.2.2
            naturality := fun m m' a ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_ },
    fun t x hP ↦ hf t x (Or.inl hP) hP, fun t x hQ ↦ hg t x (Or.inr hQ) hQ⟩
  rcases z.2.2 with hP | hQ
  · refine (hf _ _ (Or.inl (P.map a hP)) (P.map a hP)).trans (Eq.trans ?_
      (congrArg (Y.map a) (hf z.1 z.2.1 z.2.2 hP)).symm)
    exact NatTrans.naturality_apply f a
      ((z.1, ⟨_, hP⟩) : ((Δ[1] : SSet.{u}) ⊗ (P : SSet.{u})).obj m)
  · refine (hg _ _ (Or.inr (Q.map a hQ)) (Q.map a hQ)).trans (Eq.trans ?_
      (congrArg (Y.map a) (hg z.1 z.2.1 z.2.2 hQ)).symm)
    exact NatTrans.naturality_apply g a
      ((z.1, ⟨_, hQ⟩) : ((Δ[1] : SSet.{u}) ⊗ (Q : SSet.{u})).obj m)

/-- A map lifts invertible homotopies: one downstairs which is constant on a subobject, from the
image of a map, lifts to one which is constant there, from that map. -/
def LiftsInvertibleHomotopies (r : X ⟶ Y) : Prop :=
  ∀ ⦃A B : SSet.{u}⦄ (i : A ⟶ B) [Mono i] (z : B ⟶ X) (w : B ⟶ Y) (L : Homotopy (z ≫ r) w),
    L.IsInvertible → i ▷ Δ[1] ≫ L.h = fst _ _ ≫ i ≫ z ≫ r →
      ∃ (z' : B ⟶ X) (M : Homotopy z z'), M.IsInvertible ∧ M.h ≫ r = L.h ∧
        i ▷ Δ[1] ≫ M.h = fst _ _ ≫ i ≫ z

/-- The cylinder of simplices at one end of the interval. -/
def atEnd (B : SSet.{u}) (j : Fin 2) : (B ⊗ (Δ[1] : SSet.{u})).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x.2 l = j}
  map a _ hx l := hx (a.unop.toOrderHom l)

theorem eq_of_mem_atEnd {B : SSet.{u}} {j : Fin 2} {m : SimplexCategoryᵒᵖ}
    {x : (B ⊗ (Δ[1] : SSet.{u})).obj m} (hx : x ∈ (atEnd B j).obj m) :
    x.2 = (const (stdSimplex.obj₀Equiv.symm j) : B ⟶ Δ[1]).app m x.1 :=
  stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hx)))

/-- Two invertible homotopies from one map, the first constant on a subobject, are completed by
one between their ends which restricts there as the second does. -/
theorem exists_homotopy_of_homotopies [Quasicategory X] (i : A ⟶ B) {f g k : B ⟶ X}
    (M : Homotopy f g) (hM : M.IsInvertible) (hMA : i ▷ Δ[1] ≫ M.h = fst _ _ ≫ i ≫ f)
    (K : Homotopy f k) (hK : K.IsInvertible) :
    ∃ N : Homotopy g k, N.IsInvertible ∧ i ▷ Δ[1] ≫ N.h = i ▷ Δ[1] ≫ K.h := by
  let P : (B ⊗ (Δ[1] : SSet.{u})).Subcomplex := (Subcomplex.range i).preimage (fst _ _)
  let F : Δ[1] ⊗ (P : SSet.{u}) ⟶ X := snd _ _ ≫ P.ι ≫ K.h
  let G₀ : Δ[1] ⊗ (atEnd B 0 : SSet.{u}) ⟶ X :=
    lift (snd _ _ ≫ (atEnd B 0).ι ≫ fst _ _) (fst _ _) ≫ M.h
  let G₁ : Δ[1] ⊗ (atEnd B 1 : SSet.{u}) ⟶ X := snd _ _ ≫ (atEnd B 1).ι ≫ fst _ _ ≫ k
  have start : ∀ {m} (x : (B ⊗ (Δ[1] : SSet.{u})).obj m), x ∈ (atEnd B 0).obj m →
      K.h.app m x = f.app m x.1 := fun {m} x hx ↦
    (congrArg (K.h.app m) (Prod.ext rfl (eq_of_mem_atEnd hx) :
      x = (ι₀ : B ⟶ B ⊗ Δ[1]).app m x.1)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app K.h₀ m) x.1)
  have finish : ∀ {m} (x : (B ⊗ (Δ[1] : SSet.{u})).obj m), x ∈ (atEnd B 1).obj m →
      K.h.app m x = k.app m x.1 := fun {m} x hx ↦
    (congrArg (K.h.app m) (Prod.ext rfl (eq_of_mem_atEnd hx) :
      x = (ι₁ : B ⟶ B ⊗ Δ[1]).app m x.1)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app K.h₁ m) x.1)
  obtain ⟨e, heP, he₀⟩ := exists_cylinder_desc P (atEnd B 0) F G₀ fun {m} t x hP hQ ↦ by
    obtain ⟨y, hy⟩ := hP
    change i.app m y = x.1 at hy
    refine (start x hQ).trans ?_
    refine Eq.trans ?_ (congrArg (fun b ↦ M.h.app m (b, t)) hy)
    rw [← hy]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hMA m)
      ((y, t) : (A ⊗ Δ[1]).obj m)).symm
  obtain ⟨h, hPQ, h₁⟩ := exists_cylinder_desc (P ⊔ atEnd B 0) (atEnd B 1) e G₁
    fun {m} t x hx hQ ↦ by
      rcases hx with hP | h₀
      · exact (heP t x hP).trans (finish x hQ)
      · exact absurd ((h₀ 0).symm.trans (hQ 0)) (by decide)
  have hsrc : atTime 0 _ ≫ h = (P ⊔ atEnd B 0 ⊔ atEnd B 1).ι ≫ K.h := by
    refine SSet.hom_ext fun m ↦ ?_
    ext ⟨x, hx⟩
    rcases hx with (hP | h₀) | hQ
    · exact (hPQ _ x (Or.inl hP)).trans (heP _ x hP)
    · refine ((hPQ _ x (Or.inr h₀)).trans (he₀ _ x h₀)).trans (Eq.trans ?_ (start x h₀).symm)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app M.h₀ m) x.1
    · exact (h₁ _ x hQ).trans (finish x hQ).symm
  have hh : IsPointwiseInvertible h := by
    rintro ⟨x, (hP | h₀) | hQ⟩
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
        (isEquivalenceEdge_σ (K.h.app _ x))
      exact (((hPQ _ _ (Or.inl (P.map _ hP))).trans (heP _ _ (P.map _ hP))).trans
        (NatTrans.naturality_apply K.h _ x)).symm
    · refine isEquivalenceEdge_of_edge_eq (e := M.track x.1) ?_ (hM x.1)
      refine Eq.trans ?_ ((hPQ _ _ (Or.inr ((atEnd B 0).map _ h₀))).trans
        (he₀ _ _ ((atEnd B 0).map _ h₀))).symm
      exact congrArg (M.h.app _) (Prod.ext (Edge.id_edge x.1) (stdSimplex.ext _ _ fun j ↦ by
        fin_cases j <;> rfl))
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
        (isEquivalenceEdge_σ (k.app _ x.1))
      refine Eq.trans ?_ (h₁ _ _ ((atEnd B 1).map _ hQ)).symm
      exact (NatTrans.naturality_apply k _ x.1).symm
  obtain ⟨N, hN, -, hNe⟩ := exists_lift_of_homotopy hasEquivalenceHornFillers.lifts_from
    (P ⊔ atEnd B 0 ⊔ atEnd B 1) (fun _ _ ↦ hasLiftingProperty_invertibleArrowsOver_point)
    (atTime 1 _ ≫ h) K.h h hh hsrc rfl (terminal.from _) (terminal.hom_ext _ _)
    (terminal.hom_ext _ _)
  have hNA : ∀ {m} (x : (B ⊗ (Δ[1] : SSet.{u})).obj m)
      (hx : x ∈ (P ⊔ atEnd B 0 ⊔ atEnd B 1).obj m),
      N.app m x = (atTime 1 _ ≫ h).app m ⟨x, hx⟩ := fun {m} x hx ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hN m) ⟨x, hx⟩
  have end₀ : ι₀ ≫ N = g := by
    refine SSet.hom_ext fun m ↦ ?_
    ext b
    refine (hNA _ (Or.inl (Or.inr fun _ ↦ rfl))).trans
      ((hPQ _ _ (Or.inr fun _ ↦ rfl)).trans ((he₀ _ _ fun _ ↦ rfl).trans ?_))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app M.h₁ m) b
  have end₁ : ι₁ ≫ N = k := by
    refine SSet.hom_ext fun m ↦ ?_
    ext b
    exact (hNA _ (Or.inr fun _ ↦ rfl)).trans (h₁ _ _ fun _ ↦ rfl)
  refine ⟨Homotopy.ofCylinder N end₀ end₁, fun x ↦ ?_, ?_⟩
  · exact isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) rfl
      (hNe _ (isEquivalenceEdge_of_edge_eq (e := K.track x) rfl (hK x)))
  · refine SSet.hom_ext fun m ↦ ?_
    ext ⟨a, t⟩
    exact ((hNA _ (Or.inl (Or.inl ⟨a, rfl⟩))).trans (hPQ _ _ (Or.inl ⟨a, rfl⟩))).trans
      (heP _ _ ⟨a, rfl⟩)

variable {P S₀ S₁ S₂ T : SSet.{u}}

/-- In a pullback along a map lifting invertible homotopies, an equivalence of the total
quasicategory with a product over the base gives one of the pullback with the product over its
base. -/
theorem isCategoricalEquivalence_of_isPullback [Quasicategory P] [Quasicategory S₀]
    [Quasicategory S₁] [Quasicategory S₂] [Quasicategory T] {r₁ : S₁ ⟶ S₀} {r₂ : S₂ ⟶ S₀}
    {p₁ : P ⟶ S₁} {p₂ : P ⟶ S₂} (sq : IsPullback p₁ p₂ r₁ r₂)
    (hr : LiftsInvertibleHomotopies r₁) (q : S₁ ⟶ T)
    (he : IsCategoricalEquivalence_o (lift r₁ q : S₁ ⟶ S₀ ⊗ T)) :
    IsCategoricalEquivalence_o (lift p₂ (p₁ ≫ q) : P ⟶ S₂ ⊗ T) := by
  have : Quasicategory (S₀ ⊗ T) := quasicategory_tensor
  have : Quasicategory (S₂ ⊗ T) := quasicategory_tensor
  refine isCategoricalEquivalence_of_hasHomotopyLifts fun A B i _ a b H hH ↦ ?_
  let H₂ : Homotopy (a ≫ p₂) (i ≫ b ≫ fst _ _) :=
    Homotopy.ofCylinder (H.h ≫ fst _ _) (by rw [H.h₀_assoc]; simp) (by rw [H.h₁_assoc]; simp)
  obtain ⟨z₂, L₂, hL₂, hz₂, hL₂A⟩ := exists_homotopy_extension i (b ≫ fst _ _) H₂
    (hH.postcomp (fst _ _))
  have hz₂' : i ≫ z₂ ≫ r₂ = a ≫ p₁ ≫ r₁ := by rw [reassoc_of% hz₂, sq.w]
  let H₁ : Homotopy ((a ≫ p₁) ≫ lift r₁ q) (i ≫ lift (z₂ ≫ r₂) (b ≫ snd _ _)) :=
    Homotopy.ofCylinder (lift (fst _ _ ≫ i ≫ z₂ ≫ r₂) (H.h ≫ snd _ _))
      (by
        ext1
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ι₀_fst_assoc, hz₂']
          simp
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, H.h₀_assoc]
          simp)
      (by
        ext1
        · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, ι₁_fst_assoc]
          simp
        · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, H.h₁_assoc]
          simp)
  have hH₁ : H₁.IsInvertible := fun x ↦ by
    refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' (H₁.track x).edge) rfl
      (SatakeTheory.QuasicategoryFacts.isEquivalenceEdge_prod ?_ ?_)
    · refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
        (isEquivalenceEdge_σ ((i ≫ z₂ ≫ r₂).app _ x))
      exact ((congrArg ((i ≫ z₂ ≫ r₂).app _) (Edge.id_edge x)).trans
        (NatTrans.naturality_apply (i ≫ z₂ ≫ r₂) _ x)).symm
    · exact isEquivalenceEdge_of_edge_eq (e := (H.postcomp (snd _ _)).track x) rfl
        (hH.postcomp (snd _ _) x)
  obtain ⟨z₁, K, hK, hz₁, hKA⟩ := he.hasHomotopyLifts i (a ≫ p₁) (lift (z₂ ≫ r₂) (b ≫ snd _ _))
    H₁ hH₁
  let L : Homotopy (z₁ ≫ r₁) (z₂ ≫ r₂) :=
    Homotopy.ofCylinder (K.h ≫ fst _ _) (by rw [K.h₀_assoc]; simp) (by rw [K.h₁_assoc]; simp)
  have hLA : i ▷ Δ[1] ≫ L.h = fst _ _ ≫ i ≫ z₁ ≫ r₁ := by
    show i ▷ Δ[1] ≫ K.h ≫ fst _ _ = _
    rw [reassoc_of% hKA, reassoc_of% hz₁]
    show lift _ _ ≫ fst _ _ = _
    rw [CartesianMonoidalCategory.lift_fst, hz₂']
  obtain ⟨z₁', M, hM, hMr, hMA⟩ := hr i z₁ (z₂ ≫ r₂) L (hK.postcomp (fst _ _)) hLA
  let z : B ⟶ P := sq.lift z₁' z₂ (by rw [← M.h₁, Category.assoc, hMr, L.h₁])
  let M' : Homotopy (z₁ ≫ q) (z₁' ≫ q) :=
    Homotopy.ofCylinder (M.h ≫ q) (M.h₀_assoc q) (M.h₁_assoc q)
  let K' : Homotopy (z₁ ≫ q) (b ≫ snd _ _) :=
    Homotopy.ofCylinder (K.h ≫ snd _ _) (by rw [K.h₀_assoc]; simp) (by rw [K.h₁_assoc]; simp)
  obtain ⟨N, hN, hNA⟩ := exists_homotopy_of_homotopies i M' (hM.postcomp q) (by
    show i ▷ Δ[1] ≫ M.h ≫ q = _
    rw [reassoc_of% hMA]) K' (hK.postcomp (snd _ _))
  refine ⟨z, Homotopy.ofCylinder (lift L₂.h N.h) ?_ ?_, fun x ↦ ?_, ?_, ?_⟩
  · ext1
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, L₂.h₀]
      simp [z]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, N.h₀]
      simp [z]
  · ext1
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, L₂.h₁]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, N.h₁]
  · exact isEquivalenceEdge_of_edge_eq
      (e := Edge.mk' (((L₂.track x).edge, (N.track x).edge) : (S₂ ⊗ T) _⦋1⦌)) rfl
      (SatakeTheory.QuasicategoryFacts.isEquivalenceEdge_prod
        (isEquivalenceEdge_of_edge_eq (e := L₂.track x) rfl (hL₂ x))
        (isEquivalenceEdge_of_edge_eq (e := N.track x) rfl (hN x)))
  · refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, ← M.h₁, ← ι₁_comp_assoc, hMA, ι₁_fst_assoc, hz₁]
    · rw [Category.assoc, sq.lift_snd, hz₂]
  · show i ▷ Δ[1] ≫ lift L₂.h N.h = H.h
    ext1
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hL₂A]
      rfl
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, hNA]
      show i ▷ Δ[1] ≫ K.h ≫ snd _ _ = _
      rw [reassoc_of% hKA]
      exact CartesianMonoidalCategory.lift_snd _ _

end SSet
