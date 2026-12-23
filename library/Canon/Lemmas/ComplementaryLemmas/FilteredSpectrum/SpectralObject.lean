import Canon.Lemmas.ComplementaryLemmas.FilteredSpectrum.FiberTheory
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.SpectralObject.FirstPage

/-!
# The spectral sequence of a tower

For a category `C` with homotopy groups and homotopy fibres, a diagram `T : ι ⥤ C` gives a spectral
object with `H^n(i ⟶ j) = π_{-n} F(T(i) ⟶ T(j))`. For a tower `⋯ → X(1) → X(0) → X(-1) → ⋯` the
resulting spectral sequence starts with `E₁^{s,t} = π_{t-s} F(X(s) ⟶ X(s-1))`, and `d₁` is the
composite `π_{t-s} F(X(s) ⟶ X(s-1)) → π_{t-s} X(s) → π_{t-s-1} F(X(s+1) ⟶ X(s))`.
-/

universe w v u v' u'

open CategoryTheory Opposite OrderDual

namespace ComplementaryLemmas.Tower

/-- A sequence of two homomorphisms of abelian groups that is exact elementwise is exact. -/
theorem mk₂_exact {A B D : AddCommGrpCat.{w}} (f : A ⟶ B) (g : B ⟶ D) (h : Function.Exact f g) :
    (ComposableArrows.mk₂ f g).Exact :=
  ((ShortComplex.ab_exact_iff_function_exact
    (ShortComplex.mk f g (by ext x; exact h.apply_apply_eq_zero x))).2 h).exact_toComposableArrows

/-- The arrow underlying a sequence of one arrow. -/
def toArrow (ι : Type u') [Category.{v'} ι] : ComposableArrows ι 1 ⥤ Arrow ι where
  obj D := Arrow.mk (D.map' 0 1)
  map φ := Arrow.homMk (φ.app 0) (φ.app 1) (φ.naturality _).symm

variable {C : Type u} [Category.{v} C] (S : FiberTheory.{w} C) {ι : Type u'} [Category.{v'} ι]
  (T : ι ⥤ C)

/-- The map of arrows `(T(i₀) ⟶ T(i₁)) ⟶ (T(i₀) ⟶ T(i₂))` of a sequence `i₀ ⟶ i₁ ⟶ i₂`. -/
def arrowMap₁ (D : ComposableArrows ι 2) :
    Arrow.mk (T.map (D.map' 0 1)) ⟶ Arrow.mk (T.map (D.map' 0 2)) :=
  T.mapArrow.map ((toArrow ι).map ((ComposableArrows.mapFunctorArrows ι 0 1 0 2 2).app D))

/-- The map of arrows `(T(i₀) ⟶ T(i₂)) ⟶ (T(i₁) ⟶ T(i₂))` of a sequence `i₀ ⟶ i₁ ⟶ i₂`. -/
def arrowMap₂ (D : ComposableArrows ι 2) :
    Arrow.mk (T.map (D.map' 0 2)) ⟶ Arrow.mk (T.map (D.map' 1 2)) :=
  T.mapArrow.map ((toArrow ι).map ((ComposableArrows.mapFunctorArrows ι 0 2 1 2 2).app D))

/-- The first map of arrows is the identity on sources. -/
theorem arrowMap₁_left (D : ComposableArrows ι 2) : (arrowMap₁ T D).left = 𝟙 _ :=
  (congrArg T.map (D.map_id 0)).trans (T.map_id _)

/-- The second map of arrows is the identity on targets. -/
theorem arrowMap₂_right (D : ComposableArrows ι 2) : (arrowMap₂ T D).right = 𝟙 _ :=
  (congrArg T.map (D.map_id 2)).trans (T.map_id _)

/-- The spectral object of a diagram `T : ι ⥤ C`: `H^n(i ⟶ j) = π_{-n} F(T(i) ⟶ T(j))`. -/
noncomputable def spectralObject : Abelian.SpectralObject AddCommGrpCat.{w} ι where
  H n := toArrow ι ⋙ T.mapArrow ⋙ S.fiber ⋙ S.group (-n)
  δ' n₀ n₁ h :=
    { app D := pairBoundary S (T.map (D.map' 0 1)) (T.map (D.map' 1 2)) (-n₀) (-n₁) (by omega)
      naturality D D' φ := pairBoundary_naturality S _ _ (-n₀) (-n₁) (by omega)
        (T.mapArrow.map ((toArrow ι).map ((ComposableArrows.functorArrows ι 0 1 2).map φ)))
        (T.mapArrow.map ((toArrow ι).map ((ComposableArrows.functorArrows ι 1 2 2).map φ))) rfl }
  exact₁' n₀ n₁ h D := mk₂_exact _ _ (exact_pairBoundary_map S (arrowMap₁ T D)
    (arrowMap₁_left T D) rfl (-n₀) (-n₁) (by omega))
  exact₂' n D := mk₂_exact _ _ (exact_fiber_map S (arrowMap₁ T D) (arrowMap₂ T D)
    (arrowMap₁_left T D) rfl rfl (arrowMap₂_right T D) (-n))
  exact₃' n₀ n₁ h D := mk₂_exact _ _ (exact_pairBoundary S (arrowMap₁ T D) (arrowMap₂ T D)
    (arrowMap₁_left T D) rfl rfl (arrowMap₂_right T D) (-n₀) (-n₁) (by omega))

/-- The recipe for the spectral sequence of a tower, from page `1` on, out of a spectral object
indexed by the integers in decreasing order: the object at `(p, q)` of page `r` is `E^{p+q}` of
`p + r - 1 ≥ p ≥ p - 1 ≥ p - r`. -/
def towerCore : Abelian.SpectralObject.SpectralSequenceDataCore ℤᵒᵈ
    (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 where
  deg pq := pq.1 + pq.2
  i₀ r pq _ := OrderDual.toDual (pq.1 + r - 1)
  i₁ pq := OrderDual.toDual pq.1
  i₂ pq := OrderDual.toDual (pq.1 - 1)
  i₃ r pq _ := OrderDual.toDual (pq.1 - r)
  le₀₁ r pq hr := OrderDual.toDual_le_toDual.2 (by omega)
  le₁₂ pq := OrderDual.toDual_le_toDual.2 (by omega)
  le₂₃ r pq hr := OrderDual.toDual_le_toDual.2 (by omega)
  hc := by rintro r pq _ rfl _; dsimp only [Prod.fst_add, Prod.snd_add]; omega
  hc₀₂ := by rintro r pq _ rfl _; rfl
  hc₁₃ := by rintro r pq _ rfl _; exact congrArg OrderDual.toDual (add_sub_cancel_right _ _).symm
  antitone_i₀ r r' pq hr hrr' := OrderDual.toDual_le_toDual.2 (by omega)
  monotone_i₃ r r' pq hr hrr' := OrderDual.toDual_le_toDual.2 (by omega)
  i₀_prev := by
    rintro r _ pq _ rfl rfl _
    exact congrArg OrderDual.toDual (by dsimp only [Prod.fst_add]; omega)
  i₃_next := by
    rintro r _ pq _ rfl rfl _
    exact congrArg OrderDual.toDual (by dsimp only [Prod.fst_add]; omega)

/-- On page `1` the first two and the last two indices of the recipe agree. -/
instance : towerCore.HasFirstPageComputation where
  hi₀₁ _ := congrArg OrderDual.toDual (add_sub_cancel_right _ _)
  hi₂₃ _ := rfl

/-- Every spectral object indexed by the integers in decreasing order has the spectral sequence of
the recipe, because every position of every page has a differential into it and a differential out
of it. -/
instance (E : Abelian.SpectralObject AddCommGrpCat.{w} ℤᵒᵈ) :
    E.HasSpectralSequence towerCore where
  isZero_H_obj_mk₁_i₀_le _ _ _ h := (h _ rfl).elim
  isZero_H_obj_mk₁_i₃_le r _ pq h := (h (pq - (r, 1 - r)) (sub_add_cancel _ _)).elim

/-- The identification `π_k A = π_{k'} A` for `k = k'`. -/
def degreeIso {k k' : ℤ} (h : k = k') (A : C) : (S.group k).obj A ≅ (S.group k').obj A :=
  eqToIso (congrArg (fun n => (S.group n).obj A) h)

/-- The connecting homomorphism of two composable maps commutes with the identifications of equal
degrees. -/
theorem pairBoundary_degree {A B D : C} (f : A ⟶ B) (g : B ⟶ D) {k k' l l' : ℤ} (h : 1 + k' = k)
    (h' : 1 + l' = l) (e : k = l) (e' : k' = l') :
    pairBoundary S f g k k' h ≫ (degreeIso S e' _).hom =
      (degreeIso S e _).hom ≫ pairBoundary S f g l l' h' := by
  subst e e'
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable (X : ℤᵒᵖ ⥤ C)

/-- The spectral object of a tower `X`: for integers `n ≥ m` it has
`H^k(n ≥ m) = π_{-k} F(X(n) ⟶ X(m))`. -/
noncomputable def towerSpectralObject : Abelian.SpectralObject AddCommGrpCat.{w} ℤᵒᵈ :=
  spectralObject S ((orderDualEquivalence ℤ).functor ⋙ X)

/-- The spectral sequence of a tower, as a cohomological spectral sequence from page `1` on, with
`(p, q) = (s, -t)`. -/
noncomputable def towerSpectralSequence : CohomologicalSpectralSequence AddCommGrpCat.{w} 1 :=
  (towerSpectralObject S X).spectralSequence towerCore

/-- The map `X(n) ⟶ X(m)` of a tower, for `m ≤ n`. -/
abbrev towerMap (n m : ℤ) (h : m ≤ n) : X.obj (op n) ⟶ X.obj (op m) := X.map (homOfLE h).op

/-- The first page: its object at `(n, q)` is `π_k F(X(n) ⟶ X(n-1))` with `k = -q - n`. -/
noncomputable def towerE₁Iso (n m q k : ℤ) (h : m + 1 = n) (hk : -(n + q) = k) :
    ((towerSpectralSequence S X).page 1).X (n, q) ≅
      (S.group k).obj (S.fiber.obj (Arrow.mk (towerMap X n m (by omega)))) :=
  (towerSpectralObject S X).spectralSequenceFirstPageXIso towerCore (n, q) (toDual n) (toDual m)
    rfl (congrArg toDual (by omega)) (n + q) rfl ≪≫ degreeIso S hk _

/-- The first differential is the composite
`π_k F(X(n) ⟶ X(n-1)) → π_k X(n) → π_{k-1} F(X(n+1) ⟶ X(n))`. -/
theorem towerE₁Iso_d (n' n m q k k' : ℤ) (h' : n + 1 = n') (h : m + 1 = n) (hk : -(n + q) = k)
    (hk' : -(n' + q) = k') :
    ((towerSpectralSequence S X).page 1).d (n, q) (n', q) ≫ (towerE₁Iso S X n' n q k' h' hk').hom =
      (towerE₁Iso S X n m q k h hk).hom ≫ pairBoundary S (towerMap X n' n (by omega))
        (towerMap X n m (by omega)) k k' (by omega) := by
  have e := (towerSpectralObject S X).spectralSequence_first_page_d_eq towerCore (n, q) (n', q)
    (Prod.ext h' (add_zero q)) (toDual n') (toDual n) (toDual m) rfl rfl
    (congrArg toDual (by omega)) (n + q) (n' + q) rfl (by omega)
  have e' := pairBoundary_degree S (towerMap X n' n (by omega)) (towerMap X n m (by omega))
    (by omega : 1 + -(n' + q) = -(n + q)) (by omega : 1 + k' = k) hk hk'
  have j {A A' B B' D D' : AddCommGrpCat.{w}} (α : A ≅ B) (β : A' ≅ B') (γ : B ≅ D) (γ' : B' ≅ D')
      (δ : B ⟶ B') (ε : D ⟶ D') (h : δ ≫ γ'.hom = γ.hom ≫ ε) :
      (α.hom ≫ δ ≫ β.inv) ≫ (β ≪≫ γ').hom = (α ≪≫ γ).hom ≫ ε := by
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Category.assoc, h]
  exact (congrArg (· ≫ (towerE₁Iso S X n' n q k' h' hk').hom) e).trans (j _ _ _ _ _ _ e')

end ComplementaryLemmas.Tower
