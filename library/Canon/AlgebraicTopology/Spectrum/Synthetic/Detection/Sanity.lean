import Canon.AlgebraicTopology.Spectrum.Synthetic.Detection
import Canon.Lemmas.ComplementaryLemmas.SyntheticDetection.Triangles

noncomputable section

namespace ComplementaryLemmas

universe v v' u u' w

open CategoryTheory MonoidalCategory Limits Pretriangulated SSet SSet.SyntheticSpectra

section Shift

variable {C : Type u} [Category.{v} C] [HasShift C ℤ]

/-- The suspension of the map `P → ΣᵐK` adjoint to `c : ΣᵗP → K` is `c` again. -/
theorem shift_adjoint {P K : C} {t t' m z : ℤ} (hz : z = 0) (ht : t + z = t') (h : t + m = 0)
    (h' : m + t' = 0) (c : P⟦t⟧ ⟶ K) :
    (shiftFunctorZero' C z hz).inv.app (P⟦t⟧) ≫ (shiftFunctorAdd' C t z t' ht).inv.app P ≫
      ((shiftFunctorCompIsoId C t m h).inv.app P ≫ (shiftFunctor _ m).map c)⟦t'⟧' ≫
        (shiftFunctorAdd' C m t' 0 h').inv.app K = c ≫ (shiftFunctorZero C ℤ).inv.app K := by
  subst hz
  obtain rfl : t = t' := by omega
  have e₁ : (shiftFunctorZero' C (0 : ℤ) rfl).inv.app (P⟦t⟧) =
      (shiftFunctorZero C ℤ).inv.app (P⟦t⟧) := by simp [shiftFunctorZero']
  rw [e₁, shiftFunctorAdd'_add_zero_inv_app, Iso.inv_hom_id_app_assoc, Functor.map_comp,
    shift_shiftFunctorCompIsoId_inv_app, Category.assoc]
  have nat := (shiftFunctorCompIsoId C m t h').inv.naturality c
  dsimp at nat
  rw [← reassoc_of% nat]
  congr 1
  simp [shiftFunctorCompIsoId]

/-- Two ways to drop suspensions by `0`. -/
@[reassoc]
theorem shift_zero_zero {Q : C} {a z : ℤ} (ha : a = 0) (hz : z = 0) (h : a + 0 = z) :
    (shiftFunctorAdd' C a 0 z h).inv.app Q ≫ (shiftFunctorZero' C z hz).hom.app Q =
      (shiftFunctorZero C ℤ).hom.app (Q⟦a⟧) ≫ (shiftFunctorZero' C a ha).hom.app Q := by
  obtain rfl : a = z := by omega
  rw [shiftFunctorAdd'_add_zero_inv_app]

variable {D : Type u'} [Category.{v'} D] [HasShift D ℤ] {ν : C ⥤ D}
  (σ : ν ⋙ shiftFunctor D (1 : ℤ) ⟶ shiftFunctor C (1 : ℤ) ⋙ ν)

/-- For `j = 0` the class `λʲx` is the image `νc` of the map `c : ΣᵗP → K` adjoint to `x`. -/
theorem lambdaPowClass_zero {P K : C} {k t m : ℤ} (hk : k + m = 0)
    (hw : t + (0 : ℕ) + m = 0) (h : t + m = 0) (c : P⟦t⟧ ⟶ K) :
    lambdaPowClass σ 0 hk hw
        ((shiftFunctorCompIsoId C t m h).inv.app P ≫ (shiftFunctor _ m).map c) =
      (shiftFunctorZero D ℤ).hom.app _ ≫
      (shiftFunctorZero' D (k - t) (by omega)).hom.app _ ≫ ν.map c ≫
        ν.map ((shiftFunctorZero C ℤ).inv.app K) := by
  have e := shift_adjoint (z := ((0 : ℕ) : ℤ)) Nat.cast_zero rfl h
    (by rw [Nat.cast_zero] at hw ⊢; omega) c
  rw [lambdaPowClass, comparisonPow, ← ν.map_comp c, ← e]
  simp only [ν.map_comp, Category.assoc]
  exact shift_zero_zero_assoc (C := D) _ _ _ _

end Shift

section Tower

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {T : TriangleTower C} {ν : C ⥤ D} {V : D ⥤ D} [V.CommShift ℤ] {P : D}
  {α : P ⟶ V.obj (ν.obj (T.Y 0))}

/-- Lifts exist in filtrations `s ≥ 0` alone. -/
theorem IsImageLift.nonneg {s : ℤ} {β : P⟦s⟧ ⟶ V.obj (ν.obj ((T.Y s)⟦s⟧))}
    (h : IsImageLift T ν V α s β) : 0 ≤ s := by
  induction h with
  | zero => exact le_rfl
  | succ h _ _ _ _ _ _ ih => omega

/-- The lift to the stage `0` is `α` itself. -/
theorem IsImageLift.eq_of_zero {s : ℤ} {β : P⟦s⟧ ⟶ V.obj (ν.obj ((T.Y s)⟦s⟧))}
    (h : IsImageLift T ν V α s β) (hs : s = 0) :
    (hs ▸ β : P⟦(0 : ℤ)⟧ ⟶ V.obj (ν.obj ((T.Y 0)⟦(0 : ℤ)⟧))) =
      (shiftFunctorZero D ℤ).hom.app P ≫ α ≫ V.map (ν.map ((shiftFunctorZero C ℤ).inv.app _)) := by
  cases h with
  | zero => rfl
  | succ _ _ _ _ hβ => exact absurd hβ.nonneg (by omega)

/-- In filtration `0` every map is detected by its image in `VνK_0`, and by nothing else. -/
theorem isDetectedBy_zero_iff (z : P⟦(0 : ℤ)⟧ ⟶ V.obj (ν.obj ((T.K 0)⟦(0 : ℤ)⟧))) :
    IsDetectedBy T ν V α 0 z ↔ z = (shiftFunctorZero D ℤ).hom.app P ≫ α ≫
      V.map (ν.map (T.b 0)) ≫ V.map (ν.map ((shiftFunctorZero C ℤ).inv.app (T.K 0))) := by
  have nat : (shiftFunctorZero C ℤ).inv.app (T.Y 0) ≫ (T.b 0)⟦(0 : ℤ)⟧' =
      T.b 0 ≫ (shiftFunctorZero C ℤ).inv.app (T.K 0) :=
    ((shiftFunctorZero C ℤ).inv.naturality (T.b 0)).symm
  have key : ((shiftFunctorZero D ℤ).hom.app P ≫ α ≫
        V.map (ν.map ((shiftFunctorZero C ℤ).inv.app _))) ≫
          V.map (ν.map ((shiftFunctor C (0 : ℤ)).map (T.b 0))) =
      (shiftFunctorZero D ℤ).hom.app P ≫ α ≫
        V.map (ν.map (T.b 0)) ≫ V.map (ν.map ((shiftFunctorZero C ℤ).inv.app (T.K 0))) := by
    simp only [Category.assoc, ← V.map_comp, ← ν.map_comp]
    exact congrArg (fun q => (shiftFunctorZero D ℤ).hom.app P ≫ α ≫ V.map (ν.map q)) nat
  constructor
  · rintro ⟨β, hβ, rfl⟩
    exact (congrArg (· ≫ _) (hβ.eq_of_zero rfl)).trans key
  · rintro rfl
    exact ⟨_, .zero, key⟩

/-- A map detected in a filtration `s ≥ 1` goes to zero in `VνK_0`. -/
theorem IsDetectedBy.map_b_eq_zero [V.PreservesZeroMorphisms] {s : ℤ}
    {z : P⟦s⟧ ⟶ V.obj (ν.obj ((T.K s)⟦s⟧))} (h : IsDetectedBy T ν V α s z) (hs : 0 < s) :
    α ≫ V.map (ν.map (T.b 0)) = 0 := by
  obtain ⟨β, hβ, -⟩ := h
  clear z
  induction hβ with
  | zero => exact absurd hs (lt_irrefl _)
  | @succ s₀ s₁ h β β' δ hβ hδ e ih =>
    rcases hβ.nonneg.eq_or_lt with h0 | h0
    · subst h0
      have hz : β = (shiftFunctorZero D ℤ).hom.app P ≫ α ≫
        V.map (ν.map ((shiftFunctorZero C ℤ).inv.app _)) := hβ.eq_of_zero rfl
      have h₁ : δ ≫ (ν.map ((shiftFunctor C (0 : ℤ)).map (T.b 0)))⟦(1 : ℤ)⟧' = 0 :=
        comp_distTriang_mor_zero₃₁ _ hδ
      have h₂ : (β ≫ V.map (ν.map ((shiftFunctor _ (0 : ℤ)).map (T.b 0))))⟦(1 : ℤ)⟧' = 0 := by
        have n := (V.commShiftIso (1 : ℤ)).hom.naturality
          (ν.map ((shiftFunctor C (0 : ℤ)).map (T.b 0)))
        dsimp at n
        rw [← cancel_epi ((shiftFunctorAdd' D 0 1 s₁ h).hom.app P), comp_zero, Functor.map_comp,
          ← reassoc_of% e, ← n, ← V.map_comp_assoc, h₁, V.map_zero, zero_comp, comp_zero]
      have h₃ : β ≫ V.map (ν.map ((shiftFunctor _ (0 : ℤ)).map (T.b 0))) = 0 :=
        (shiftFunctor D (1 : ℤ)).map_injective (h₂.trans (Functor.map_zero _ _ _).symm)
      have n' : (shiftFunctorZero C ℤ).inv.app (T.Y 0) ≫ (T.b 0)⟦(0 : ℤ)⟧' =
          T.b 0 ≫ (shiftFunctorZero C ℤ).inv.app (T.K 0) :=
        ((shiftFunctorZero C ℤ).inv.naturality (T.b 0)).symm
      rw [hz, Category.assoc, Category.assoc, ← V.map_comp, ← ν.map_comp, n', ν.map_comp,
        V.map_comp] at h₃
      rwa [← cancel_epi ((shiftFunctorZero D ℤ).hom.app P), ← cancel_mono
        (V.map (ν.map ((shiftFunctorZero C ℤ).inv.app (T.K 0)))), comp_zero, zero_comp,
        Category.assoc, Category.assoc]
    · exact ih h0

/-- The zero map lifts to every stage. -/
theorem isImageLift_zero [V.PreservesZeroMorphisms]
    (hT : ∀ (s₀ s₁ : ℤ) (h : s₀ + 1 = s₁), 0 ≤ s₀ → ∃ δ, IsImageBoundary T ν h δ) {s : ℤ}
    (hs : 0 ≤ s) : IsImageLift T ν V (0 : P ⟶ _) s 0 := by
  induction s, hs using Int.leInduction with
  | base =>
    have h : IsImageLift T ν V (0 : P ⟶ _) 0 _ := .zero
    rwa [zero_comp, comp_zero] at h
  | succ s hs ih =>
    obtain ⟨δ, hδ⟩ := hT s (s + 1) rfl hs
    exact .succ rfl 0 0 δ ih hδ (by rw [zero_comp, Functor.map_zero, comp_zero])

end Tower

/-- The reduction `A → M ⊗ A` given by `u : 𝟙 → M` is natural. -/
@[reassoc]
theorem reduction_naturality {D : Type u} [Category.{v} D] [MonoidalCategory D] {M A B : D}
    (u : 𝟙_ D ⟶ M) (f : A ⟶ B) :
    (λ_ A).inv ≫ u ▷ A ≫ M ◁ f = f ≫ (λ_ B).inv ≫ u ▷ B := by
  rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]

/-- The reduction of a composite. -/
theorem reduction_comp {D : Type u} [Category.{v} D] [MonoidalCategory D] {M P Q A B B' : D}
    (u : 𝟙_ D ⟶ M) (p : P ⟶ Q) (q : Q ⟶ A) (g : A ⟶ B) (i : B ⟶ B') :
    (p ≫ q ≫ (λ_ A).inv ≫ u ▷ A) ≫ M ◁ (g ≫ i) =
      p ≫ (q ≫ g) ≫ i ≫ (λ_ B').inv ≫ u ▷ B' := by
  simp only [Category.assoc, reduction_naturality]

/-- The class of `νa` is detected in filtration `0` by the image of `a` in `K_0`, also after a
functor `W` with a natural map `θ : A → WA`. -/
theorem isDetectedBy_nu {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
    (T : TriangleTower C) {ν : C ⥤ D}
    (σ : ν ⋙ shiftFunctor D (1 : ℤ) ⟶ shiftFunctor C (1 : ℤ) ⋙ ν) {M : D}
    [(tensorLeft M).CommShift ℤ] (u : 𝟙_ D ⟶ M) {W : D ⥤ D} [W.CommShift ℤ] (θ : 𝟭 D ⟶ W)
    {P X : C} {k t m : ℤ} (hk : k + m = 0)
    (hw : t + (0 : ℕ) + m = 0) (h : t + m = 0) (a : P⟦t⟧ ⟶ X) (b : X ⟶ T.Y 0) :
    IsDetectedBy T ν (W ⋙ tensorLeft M)
      (((shiftFunctorZero' D (k - t) (by omega)).hom.app _ ≫ ν.map a ≫ θ.app _ ≫
        (λ_ _).inv ≫ u ▷ _) ≫ M ◁ W.map (ν.map b)) 0
      ((lambdaPowClass σ 0 hk hw ((shiftFunctorCompIsoId _ t m h).inv.app P ≫
        (shiftFunctor _ m).map (a ≫ b ≫ T.b 0)) ≫ θ.app _) ≫ (λ_ _).inv ≫ u ▷ _) := by
  have e {A B : D} (f : A ⟶ B) : θ.app A ≫ W.map f = f ≫ θ.app B := (θ.naturality f).symm
  have e' {A B E : D} (f : A ⟶ B) (g : W.obj B ⟶ E) :
    θ.app A ≫ W.map f ≫ g = f ≫ θ.app B ≫ g := by rw [← Category.assoc, e, Category.assoc]
  have hM {A B : D} (f : A ⟶ B) : (tensorLeft M).map f = M ◁ f := rfl
  rw [isDetectedBy_zero_iff, lambdaPowClass_zero, ν.map_comp, ν.map_comp]
  simp only [Functor.comp_map, hM, Category.assoc, reduction_naturality,
    reduction_naturality_assoc, e']

section Synthetic

variable {Sp : SSet.{u}} [Preadditive (hoFunctor.obj Sp)] [HasZeroObject (hoFunctor.obj Sp)]
  [HasShift (hoFunctor.obj Sp) ℤ] [∀ n : ℤ, (shiftFunctor (hoFunctor.obj Sp) n).Additive]
  [Pretriangulated (hoFunctor.obj Sp)] [MonoidalCategory (hoFunctor.obj Sp)]
  [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ]
  {H : hoFunctor.obj Sp} (S : SyntheticSpectra.{w} Sp H)

/-- The image of `j` consists of cycles for all differentials. -/
theorem j_mem_cyclesE1 (A : CategoryTheory.ExactCouple.{v}) (l : ℕ) (s n : ℤ) (y : A.D s n) :
    (A.j s n).hom y ∈ A.cyclesE1 l s n := by
  rw [ExactCouple.cyclesE1, AddSubgroup.mem_comap, ← AddMonoidHom.comp_apply,
    ← AddCommGrpCat.hom_comp, A.j_k]
  exact zero_mem _

/-- The element of `E₂^{0,t}(X)` that `a ∈ π_tX` gives, the Hurewicz image of `a`. -/
def hurewiczE1 {X : hoFunctor.obj Sp} (R : AdamsResolution 2 H X) {t m : ℤ} (h : t + m = 0)
    (a : (𝟙_ _)⟦t⟧ ⟶ X) : 𝟙_ _ ⟶ (R.K 0)⟦m⟧ :=
  (shiftFunctorCompIsoId _ t m h).inv.app _ ≫ (a ≫ R.base.inv ≫ R.b 0)⟦m⟧'

omit [SymmetricCategory (hoFunctor.obj Sp)] [MonoidalPreadditive (hoFunctor.obj Sp)]
  [(curriedTensor (hoFunctor.obj Sp)).CommShift₂Int]
  [NatTrans.CommShift (leftUnitorNatIso (hoFunctor.obj Sp)).hom ℤ] in
/-- The Hurewicz image of `a` is a cycle for all differentials. -/
theorem hurewiczE1_mem {X : hoFunctor.obj Sp} (R : AdamsResolution 2 H X) {t m : ℤ} (h : t + m = 0)
    (a : (𝟙_ _)⟦t⟧ ⟶ X) (l : ℕ) : hurewiczE1 R h a ∈
      (R.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))).cyclesE1 l 0 m := by
  have e : hurewiczE1 R h a = ((shiftFunctorCompIsoId _ t m h).inv.app _ ≫
      (shiftFunctor _ m).map (a ≫ R.base.inv)) ≫ (R.b 0)⟦m⟧' := by
    rw [hurewiczE1, ← Category.assoc a, Functor.map_comp, Category.assoc]
  rw [e]
  exact j_mem_cyclesE1 (R.exactCouple (preadditiveCoyoneda.obj (Opposite.op (𝟙_ _)))) l 0 m _

/-- The class of `νa`, for `a ∈ π_tX`, in `π_{t,t}(νX/λʳ⁻¹)`. -/
def nuClass {X : hoFunctor.obj Sp} (r : WithTop ℤ) {k t : ℤ} (hk : k - t = 0)
    (a : (𝟙_ _)⟦t⟧ ⟶ X) : S.nu.bigradedSphere k t ⟶ pageUnit S r ⊗ S.nu.obj X :=
  (shiftFunctorZero' _ (k - t) hk).hom.app _ ≫ S.nu.map a ≫ (λ_ _).inv ≫ toPageUnit S r ▷ _

/-- The class of `νa` is detected in filtration `0` by the Hurewicz image of `a`. -/
theorem isDetectedByLambdaPow_nuClass {X : hoFunctor.obj Sp} (R : AdamsResolution 2 H X)
    (r : WithTop ℤ) {k t m : ℤ} (hk : k + m = 0) (hw : t + (0 : ℕ) + m = 0) (h : t + m = 0)
    (a : (𝟙_ _)⟦t⟧ ⟶ X) :
    IsDetectedByLambdaPow S R r (W := 𝟭 _) (fun A => 𝟙 A) 0 hk hw
      (QuotientAddGroup.mk' _ ⟨hurewiczE1 R h a, hurewiczE1_mem R h a _⟩)
      (nuClass S r (by omega) a) := by
  have key := isDetectedBy_nu R.toTriangleTower S.σ (toPageUnit S r) (𝟙 (𝟭 _)) hk hw h a R.base.inv
  have e : nuClass S r (show k - t = 0 by omega) a =
    (shiftFunctorZero' _ (k - t) (by omega)).hom.app _ ≫ S.nu.map a ≫ (𝟙 (𝟭 _) : 𝟭 _ ⟶ _).app _ ≫
        (λ_ _).inv ≫ toPageUnit S r ▷ _ := by
    rw [nuClass]
    congr 2
    exact (Category.id_comp _).symm
  refine ⟨_, hurewiczE1_mem R h a _, _, rfl, ?_, e ▸ key⟩
  exact (Category.comp_id _).trans (Category.comp_id _)

/-- The isomorphism `A ≅ Σ^{0,0}A` is natural. -/
def lambdaPowZeroHom : 𝟭 (hoFunctor.obj S.carrier) ⟶
    tensorLeft ((S.nu.obj ((𝟙_ _)⟦-((0 : ℕ) : ℤ)⟧))⟦((0 : ℕ) : ℤ)⟧) where
  app A := (S.lambdaPowSourceIso 0 A).hom
  naturality _ _ f := (reduction_naturality _ f).symm.trans (Category.assoc _ _ _).symm

/-- If `f` has Adams filtration `0`, the image of the class of `νa` under `f̂_{r-1}` is detected by
the Hurewicz image of `f ∘ a`. -/
theorem isDetectedByLambdaPow_nuClass_comp {X Y : hoFunctor.obj Sp} (R : AdamsResolution 2 H Y)
    (r : WithTop ℤ) {k t m : ℤ} (hk : k + m = 0) (hw : t + (0 : ℕ) + m = 0) (h : t + m = 0)
    (a : (𝟙_ _)⟦t⟧ ⟶ X) (f : X ⟶ Y) (g : S.nu.obj X ⟶ S.lambdaPowSource 0 (S.nu.obj Y))
    (hg : S.nu.map f = g ≫ S.lambdaPow 0 (S.nu.obj Y)) :
    IsDetectedByLambdaPow S R r (W := tensorLeft _) (S.lambdaPowBigraded 0) 0 hk hw
      (QuotientAddGroup.mk' _ ⟨hurewiczE1 R h (a ≫ f), hurewiczE1_mem R h (a ≫ f) _⟩)
      (nuClass S r (by omega) a ≫ pageMap S g r) := by
  have key := isDetectedBy_nu R.toTriangleTower S.σ (toPageUnit S r) (lambdaPowZeroHom S) hk hw h
    (a ≫ f) R.base.inv
  have e : nuClass S r (show k - t = 0 by omega) a ≫
      pageMap S g r =
    (shiftFunctorZero' _ (k - t) (by omega)).hom.app _ ≫ S.nu.map (a ≫ f) ≫
      (lambdaPowZeroHom S).app _ ≫ (λ_ _).inv ≫ toPageUnit S r ▷ _ := by
    have hg' : S.nu.map (a ≫ f) = S.nu.map a ≫ g :=
      (S.nu.map_comp a f).trans (congrArg _ (hg.trans (Category.comp_id _)))
    rw [hg']
    exact reduction_comp _ _ _ _ _
  refine ⟨_, hurewiczE1_mem R h _ _, _, rfl, ?_, e ▸ key⟩
  exact (Category.assoc _ _ _).trans ((congrArg _ ((Iso.hom_inv_id_assoc _ _))).trans
    (Category.comp_id _))

/-- The stages of an Adams resolution give triangles of synthetic spectra. -/
theorem exists_isImageBoundary {X : hoFunctor.obj Sp} {p : ℕ} [Fact p.Prime]
    (R : AdamsResolution p H X) {s₀ s₁ : ℤ} (h : s₀ + 1 = s₁) (hs : 0 ≤ s₀) :
    ∃ δ, IsImageBoundary R.toTriangleTower S.nu h δ := by
  obtain ⟨i, hi⟩ := exists_shifted_triangle (rot_of_distTriang _ (R.distinguished s₀ s₁ h)) s₀
    ((shiftFunctorAdd' (hoFunctor.obj Sp) 1 s₀ s₁ (by omega)).symm.app _)
  have ha : TrivialOnHomology H (-(shiftFunctor _ (1 : ℤ)).map (R.a s₀ s₁ h)) := by
    rw [← Category.comp_id (-(shiftFunctor _ (1 : ℤ)).map (R.a s₀ s₁ h)), Preadditive.neg_comp,
      ← Preadditive.comp_neg]
    exact trivialOnHomology_comp_right (trivialOnHomology_shift (trivialOnHomology_a R h hs) 1) _
  obtain ⟨δ, hδ, -⟩ := S.exists_distinguished _ hi (trivialOnHomology_comp_left
    (trivialOnHomology_comp_right (trivialOnHomology_shift ha _) _) _)
  exact ⟨δ, hδ⟩

/-- The zero class is detected by `0` in every filtration `s ≥ 0`. -/
theorem isDetectedByLambdaPow_zero {X : hoFunctor.obj Sp} (R : AdamsResolution 2 H X)
    (r : WithTop ℤ) {W : hoFunctor.obj S.carrier ⥤ hoFunctor.obj S.carrier} [W.CommShift ℤ]
    [W.PreservesZeroMorphisms] (ε : ∀ A, W.obj A ⟶ A) {k w s m : ℤ} (j : ℕ) (hk : k + m = 0)
    (hw : w + j + m = s) (hs : 0 ≤ s) : IsDetectedByLambdaPow S R r ε j hk hw 0 0 := by
  refine ⟨0, zero_mem _, 0, rfl, ?_, ?_⟩
  · rw [zero_comp, lambdaPowClass, Functor.map_zero, zero_comp, comp_zero, Functor.map_zero,
      comp_zero, comp_zero]
    rfl
  · have : (W ⋙ tensorLeft (pageUnit S r)).PreservesZeroMorphisms := inferInstance
    exact ⟨0, by
      rw [zero_comp]
      exact isImageLift_zero (fun _ _ h h' => exists_isImageBoundary S R h h') hs, by
      rw [zero_comp, zero_comp]⟩

end Synthetic

end ComplementaryLemmas

end
