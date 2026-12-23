/-
The Alexander matrix presents the homology of a covering relative to a fibre.
-/
import Canon.Lemmas.Checks.FibreHomology.FreeDifferentials
import Canon.Lemmas.Checks.FibreHomology.PathClass

/-!
# The homology of a covering relative to a fibre

Let `p : E → X` be a covering with path connected total space and a commutative group `A` of
covering transformations.  The first integral homology of `E` relative to the fibre of a point is
a module over `ℤ[A]`.  It is presented by the matrix of the free differentials of the relators of
any presentation of the fundamental group of `X`, with finitely many generators, read in `ℤ[A]`.

## Main definitions and results

* `Checks.FibreHomology.deckChar`: the character of the fundamental group of `X` with values in `A`
  that sends the loop below a path from `a +ᵥ e` to `e` to `a`.
* `Checks.FibreHomology.FibreModule`: the homology relative to a fibre, as a module over `ℤ[A]`.
* `Checks.FibreHomology.exists_presentation`: its presentation.
-/

open CategoryTheory AlgebraicTopology Set Alexander AddMonoidAlgebra Function

noncomputable section

namespace Checks.FibreHomology

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {A : Type} [AddCommGroup A]
  [AddAction A E] {p : E → X} (hp : IsAddQuotientCoveringMap p A) (e : E)

/-- A covering transformation as a continuous map. -/
def deck (a : A) : C(E, E) :=
  ⟨fun y => a +ᵥ y, hp.continuous_const_vadd a⟩

/-- Covering transformations preserve the fibres. -/
theorem mapsTo_deck (x : X) (a : A) : MapsTo (deck hp a) (p ⁻¹' {x}) (p ⁻¹' {x}) := fun _ hy =>
  (hp.map_vadd a).trans hy

omit [TopologicalSpace E] [TopologicalSpace X] in
/-- A point is in its fibre. -/
theorem mem_fibre : e ∈ p ⁻¹' {p e} :=
  rfl

include hp in
/-- The translates of a point are in its fibre. -/
theorem vadd_mem_fibre (a : A) : a +ᵥ e ∈ p ⁻¹' {p e} :=
  hp.map_vadd a

/-- The map of the homology relative to a fibre induced by a covering transformation. -/
def deckRel (x : X) (a : A) : relH ℤ (p ⁻¹' {x}) ⟶ relH ℤ (p ⁻¹' {x}) :=
  relativeHomology.map ℤ (deck hp a) (subset_univ _) (subset_univ _) (mapsTo_univ _ univ)
    (mapsTo_deck hp x a) 1

/-- The translate of a path by a covering transformation. -/
def shift (a : A) {y z : E} (Γ : Path y z) : Path (a +ᵥ y) (a +ᵥ z) where
  toFun t := a +ᵥ Γ t
  continuous_toFun := (hp.continuous_const_vadd a).comp Γ.continuous
  source' := congrArg (a +ᵥ ·) Γ.source
  target' := congrArg (a +ᵥ ·) Γ.target

/-- Covering transformations act on the classes of paths with end points in a fibre. -/
theorem deckRel_pathRel {x : X} (a : A) {y z : E} (Γ : Path y z) (hy : y ∈ p ⁻¹' {x})
    (hz : z ∈ p ⁻¹' {x}) :
    (deckRel hp x a).hom (pathRel ℤ (p ⁻¹' {x}) Γ) = pathRel ℤ (p ⁻¹' {x}) (shift hp a Γ) :=
  map_pathRel ℤ (deck hp a) (mapsTo_deck hp x a) Γ hy hz

variable {e}

/-- The loop below a path from `a +ᵥ e` to `e`. -/
def loopBelow {a : A} (Γ : Path (a +ᵥ e) e) : FundamentalGroup X (p e) :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((Γ.map hp.continuous).cast (hp.map_vadd a).symm rfl))

variable (e) in
/-- The character with values in the group of covering transformations that sends the loop below
a path from `a +ᵥ e` to `e` to `a`. -/
def deckChar : FundamentalGroup X (p e) →* Multiplicative A :=
  (MulEquiv.inv' (Multiplicative A)).symm.toMonoidHom.comp
    (hp.toMultiplicative.fundamentalGroupToMulOpposite ⟨e, rfl⟩)

/-- The value of the character on the loop below a path. -/
theorem deckChar_loopBelow {a : A} (Γ : Path (a +ᵥ e) e) :
    deckChar hp e (loopBelow hp Γ) = Multiplicative.ofAdd a := by
  have h1 : hp.toMultiplicative.fundamentalGroupToMulOpposite ⟨e, rfl⟩ (loopBelow hp Γ) =
      MulOpposite.op (Multiplicative.ofAdd (-a)) := by
    rw [hp.toMultiplicative.fundamentalGroupToMulOpposite_apply_eq_Iff]
    let e' : p ⁻¹' {p e} := ⟨-a +ᵥ e, hp.map_vadd _⟩
    let Γ' : Path e (-a +ᵥ e) := (shift hp (-a) Γ).cast (neg_vadd_vadd a e).symm rfl
    change (e' : E) = _
    rw [← hp.toMultiplicative.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩) (ey := e')
      (γ := loopBelow hp Γ) (Γ := Path.Homotopic.Quotient.mk Γ')]
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    exact hp.map_vadd (-a)
  unfold deckChar
  rw [MonoidHom.comp_apply, h1]
  change (Multiplicative.ofAdd (-a))⁻¹ = _
  rw [ofAdd_neg, inv_inv]

/-- Every loop of the base is the loop below a path that ends at `e`. -/
theorem exists_loopBelow_eq (g : FundamentalGroup X (p e)) :
    ∃ (a : A) (Γ : Path (a +ᵥ e) e), loopBelow hp Γ = g := by
  induction g using Path.Homotopic.Quotient.ind with | mk γ =>
  have h0 : (γ.symm : C(unitInterval, X)) 0 = p e := γ.symm.source
  set L := hp.isCoveringMap.liftPath γ.symm e h0 with hL
  have hlift : ∀ t, p (L t) = γ.symm t := fun t =>
    congrFun (hp.isCoveringMap.liftPath_lifts γ.symm e h0) t
  have h1 : p (L 1) = p e := (hlift 1).trans γ.symm.target
  obtain ⟨a, ha⟩ := hp.apply_eq_iff_mem_orbit.1 h1
  let δ : Path e (a +ᵥ e) := ⟨L, hp.isCoveringMap.liftPath_zero γ.symm e h0, ha.symm⟩
  refine ⟨a, δ.symm, congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))⟩
  change p (L (unitInterval.symm t)) = γ t
  rw [hlift]
  exact congrArg γ (unitInterval.symm_symm t)

/-- The product of the loops below two paths is the loop below the second path, translated,
followed by the first. -/
theorem loopBelow_mul {a b : A} (Γ : Path (a +ᵥ e) e) (Δ : Path (b +ᵥ e) e) :
    loopBelow hp (((shift hp a Δ).cast (add_vadd a b e) rfl).trans Γ) =
      loopBelow hp Γ * loopBelow hp Δ := by
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  change p ((((shift hp a Δ).cast (add_vadd a b e) rfl).trans Γ) t) =
    (((Δ.map hp.continuous).cast (hp.map_vadd b).symm rfl).trans
      ((Γ.map hp.continuous).cast (hp.map_vadd a).symm rfl)) t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hp.map_vadd a
  · rfl

/-- The inverse of the loop below a path is the loop below the translated reversed path. -/
theorem loopBelow_inv {a : A} (Γ : Path (a +ᵥ e) e) :
    loopBelow hp ((shift hp (-a) Γ.symm).cast rfl (neg_vadd_vadd a e).symm) =
      (loopBelow hp Γ)⁻¹ := by
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  exact hp.map_vadd (-a)

/-- Two paths with the same end points over homotopic loops have the same class relative to the
fibre. -/
theorem pathRel_eq_of_loopBelow_eq {a : A} {Γ Δ : Path (a +ᵥ e) e}
    (h : loopBelow hp Γ = loopBelow hp Δ) :
    pathRel ℤ (p ⁻¹' {p e}) Γ = pathRel ℤ (p ⁻¹' {p e}) Δ := by
  refine pathRel_eq_of_homotopic ℤ (Path.Homotopic.Quotient.exact
    (hp.isCoveringMap.injective_path_homotopic_map (a +ᵥ e) e ?_)) (vadd_mem_fibre hp e a) rfl
  have h1 := congrArg (fun q : Path.Homotopic.Quotient (p e) (p e) =>
    q.cast (hp.map_vadd a) rfl) h
  exact h1

section Points

variable (e)

/-- The class of a translate of the base point in the homology of degree zero of the fibre. -/
def fibrePoint (a : A) : (singularChainComplexB ℤ (p ⁻¹' {p e})).homology 0 :=
  pointClass ℤ (⟨a +ᵥ e, vadd_mem_fibre hp e a⟩ : p ⁻¹' {p e})

/-- The combination of the points of the fibre with given coefficients. -/
def fibreSum : AddMonoidAlgebra ℤ A →+ (singularChainComplexB ℤ (p ⁻¹' {p e})).homology 0 :=
  (Finsupp.liftAddHom fun a : A => zmultiplesHom _ (fibrePoint hp e a)).comp
    (coeffAddEquiv : AddMonoidAlgebra ℤ A ≃+ (A →₀ ℤ)).toAddMonoidHom

/-- The combination with one coefficient. -/
theorem fibreSum_single (a : A) : fibreSum hp e (single a 1) = fibrePoint hp e a := by
  change Finsupp.liftAddHom _ (single a (1 : ℤ) : AddMonoidAlgebra ℤ A).coeff = _
  rw [coeff_single, Finsupp.liftAddHom_apply_single]
  exact one_zsmul _

include hp in
/-- A fibre is totally disconnected. -/
theorem totallyDisconnectedSpace_fibre : TotallyDisconnectedSpace (p ⁻¹' {p e}) := by
  have h : IsCoveringMap p := hp.isCoveringMap
  have := (h (p e)).discreteTopology_fiber
  infer_instance

/-- The points of the fibre are independent. -/
theorem fibreSum_injective : Injective (fibreSum hp e) := by
  have := totallyDisconnectedSpace_fibre hp e
  have hcancel := hp.isCancelVAdd
  have hinj : Injective fun a : A => (⟨a +ᵥ e, vadd_mem_fibre hp e a⟩ : p ⁻¹' {p e}) :=
    fun a b h => hcancel.right_cancel a b e (congrArg Subtype.val h)
  obtain ⟨L, hL⟩ := exists_linearMap_pointClass_single ℤ (p ⁻¹' {p e})
  have key : ∀ q : AddMonoidAlgebra ℤ A, L (fibreSum hp e q) =
      Finsupp.mapDomain (fun a : A => (⟨a +ᵥ e, vadd_mem_fibre hp e a⟩ : p ⁻¹' {p e})) q.coeff := by
    intro q
    induction q using AddMonoidAlgebra.induction_on with
    | of a =>
      rw [of_apply, toAdd_ofAdd, fibreSum_single, coeff_single, Finsupp.mapDomain_single]
      exact hL _
    | add x y hx hy => rw [map_add, map_add, hx, hy, coeff_add, Finsupp.mapDomain_add]
    | smul n x hx =>
      rw [map_zsmul, coeff_smul, Finsupp.mapDomain_smul, ← hx]
      exact map_zsmul L n _
  intro x y h
  have h1 := (key x).symm.trans ((congrArg L h).trans (key y))
  exact coeff_injective (Finsupp.mapDomain_injective hinj h1)

/-- Every class of degree zero of the fibre is a combination of translates of the base point. -/
theorem fibreSum_surjective : Surjective (fibreSum hp e) := by
  have := totallyDisconnectedSpace_fibre hp e
  intro y
  have hy : y ∈ Submodule.span ℤ (range (pointClassBasis ℤ (p ⁻¹' {p e}))) :=
    (pointClassBasis ℤ (p ⁻¹' {p e})).mem_span y
  induction hy using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := h
    obtain ⟨a, rfl⟩ := hp.apply_eq_iff_mem_orbit.1 hx
    exact ⟨single a 1, (fibreSum_single hp e a).trans (pointClassBasis_apply ℤ _ _).symm⟩
  | zero => exact ⟨0, map_zero _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | smul n _ _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨n • a, (map_zsmul (fibreSum hp e) n a).trans (int_smul_eq_zsmul _ n _).symm⟩

end Points

section Module

variable {α : Type*} [DecidableEq α] {π : FreeGroup α →* FundamentalGroup X (p e)}
  {N : Type*} [AddCommGroup N] [Module (AddMonoidAlgebra ℤ A) N]
  {Φ : N ≃+ relH ℤ (p ⁻¹' {p e})}
  (hΦ : ∀ (a : A) (m : N), Φ ((single a (1 : ℤ) : AddMonoidAlgebra ℤ A) • m) =
    (deckRel hp (p e) a).hom (Φ m))
  {f : (α → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] N}
  (hf : ∀ j, ∃ (a : A) (Γ : Path (a +ᵥ e) e), loopBelow hp Γ = π (FreeGroup.of j) ∧
    Φ (f (Pi.single j 1)) = pathRel ℤ (p ⁻¹' {p e}) Γ)

include hΦ hf in
/-- A linear map that sends the basis vectors to the classes of paths over the generators sends
the free differential of a word to the class of a path over the word. -/
theorem exists_path_multiRow (w : FreeGroup α) :
    ∃ (a : A) (Γ : Path (a +ᵥ e) e), loopBelow hp Γ = π w ∧
      Φ (f (multiRow ((deckChar hp e).comp π) w)) = pathRel ℤ (p ⁻¹' {p e}) Γ := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    refine ⟨0, (Path.refl e).cast (zero_vadd A e) rfl, ?_, ?_⟩
    · rw [map_one]
      rfl
    · rw [multiRow_one, map_zero, map_zero, pathRel_cast, pathRel_refl ℤ (mem_fibre e)]
  | of j =>
    obtain ⟨a, Γ, h1, h2⟩ := hf j
    exact ⟨a, Γ, h1, by rw [multiRow_of, h2]⟩
  | inv_of j ih =>
    obtain ⟨a, Γ, h1, h2⟩ := ih
    refine ⟨-a, (shift hp (-a) Γ.symm).cast rfl (neg_vadd_vadd a e).symm, ?_, ?_⟩
    · rw [loopBelow_inv, h1, map_inv]
    · have h3 : ((deckChar hp e).comp π) (FreeGroup.of j)⁻¹ = Multiplicative.ofAdd (-a) := by
        rw [map_inv, MonoidHom.comp_apply, ← h1, deckChar_loopBelow, ofAdd_neg]
      rw [multiRow_inv, h3, toAdd_ofAdd, map_neg, map_neg, map_smul, hΦ, h2, pathRel_cast,
        ← deckRel_pathRel hp (-a) Γ.symm (mem_fibre e) (vadd_mem_fibre hp e a),
        pathRel_symm ℤ Γ (vadd_mem_fibre hp e a) (mem_fibre e), map_neg]
  | mul u v hu hv =>
    obtain ⟨a, Γ, h1, h2⟩ := hu
    obtain ⟨b, Δ, h3, h4⟩ := hv
    refine ⟨a + b, ((shift hp a Δ).cast (add_vadd a b e) rfl).trans Γ, ?_, ?_⟩
    · rw [loopBelow_mul, h1, h3, map_mul]
    · have h5 : ((deckChar hp e).comp π) u = Multiplicative.ofAdd a := by
        rw [MonoidHom.comp_apply, ← h1, deckChar_loopBelow]
      rw [multiRow_mul, h5, toAdd_ofAdd, map_add, map_add, map_smul, hΦ, h2, h4,
        pathRel_trans ℤ _ Γ (vadd_mem_fibre hp e (a + b)) (vadd_mem_fibre hp e a)
          (mem_fibre e),
        pathRel_cast, ← deckRel_pathRel hp a Δ (vadd_mem_fibre hp e b) (mem_fibre e), add_comm]

/-- The connecting map of the pair of the covering space and the fibre. -/
abbrev fibreBoundary (x : X) :
    relH ℤ (p ⁻¹' {x}) ⟶ (singularChainComplexB ℤ (p ⁻¹' {x})).homology 0 :=
  relativeHomology.boundary ℤ univ (p ⁻¹' {x}) (subset_univ _) 0

include hΦ hf in
/-- The boundary of the class of a multiple of a basis vector by a basis element. -/
theorem boundary_single_single (j : α) (b : A) :
    (fibreBoundary (p e)).hom (Φ (f (Pi.single j (single b 1)))) +
      fibreSum hp e (single b 1 * augVec ((deckChar hp e).comp π) j) = 0 := by
  obtain ⟨a, Γ, h1, h2⟩ := hf j
  have h3 : ((deckChar hp e).comp π) (FreeGroup.of j) = Multiplicative.ofAdd a := by
    rw [MonoidHom.comp_apply, ← h1, deckChar_loopBelow]
  have h4 : (Pi.single j (single b (1 : ℤ)) : α → AddMonoidAlgebra ℤ A) =
      (single b (1 : ℤ) : AddMonoidAlgebra ℤ A) • Pi.single j 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have h5 : (fibreBoundary (p e)).hom (Φ (f (Pi.single j (single b (1 : ℤ))))) =
      fibrePoint hp e b - fibrePoint hp e (b + a) := by
    rw [h4, map_smul, hΦ, h2, deckRel_pathRel hp b Γ (vadd_mem_fibre hp e a) (mem_fibre e)]
    refine (boundary_pathRel ℤ (shift hp b Γ) ((hp.map_vadd b).trans (hp.map_vadd a))
      (hp.map_vadd b)).trans ?_
    unfold fibrePoint
    simp only [add_vadd]
  rw [h5]
  unfold augVec
  rw [h3, toAdd_ofAdd, mul_sub, single_mul_single, mul_one, mul_one, map_sub, fibreSum_single,
    fibreSum_single]
  abel

include hΦ hf in
/-- The boundary of the image of a vector is, up to sign, its product with the vector of the
`χ x_j - 1`, as a combination of the points of the fibre. -/
theorem boundary_apply [Fintype α] (v : α → AddMonoidAlgebra ℤ A) :
    (fibreBoundary (p e)).hom (Φ (f v)) +
      fibreSum hp e (v ⬝ᵥ augVec ((deckChar hp e).comp π)) = 0 := by
  let D (j : α) : AddMonoidAlgebra ℤ A →+ (singularChainComplexB ℤ (p ⁻¹' {p e})).homology 0 :=
    (fibreBoundary (p e)).hom.toAddMonoidHom.comp (Φ.toAddMonoidHom.comp
      (f.toAddMonoidHom.comp (AddMonoidHom.single (fun _ => AddMonoidAlgebra ℤ A) j))) +
      (fibreSum hp e).comp (AddMonoidHom.mulRight (augVec ((deckChar hp e).comp π) j))
  have hD : ∀ j q, D j q = 0 := fun j q => by
    induction q using AddMonoidAlgebra.induction_on with
    | of b => exact boundary_single_single hp hΦ hf j b
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
    | smul n x hx => rw [map_zsmul, hx, zsmul_zero]
  have h1 : (fibreBoundary (p e)).hom (Φ (f v)) +
      fibreSum hp e (v ⬝ᵥ augVec ((deckChar hp e).comp π)) = ∑ j, D j (v j) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    rw [map_sum, map_sum, map_sum, sum_dotProduct, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [single_dotProduct]
    rfl
  rw [h1]
  exact Finset.sum_eq_zero fun j _ => hD j (v j)

end Module

/-! ### The kernel and the image -/

/-- The image of a loop of the covering space has trivial character. -/
theorem map_mem_ker_deckChar (g : FundamentalGroup E e) :
    FundamentalGroup.map ⟨p, hp.continuous⟩ e g ∈ (deckChar hp e).ker := by
  induction g using Path.Homotopic.Quotient.ind with | mk γ =>
  exact deckChar_loopBelow hp (γ.cast (zero_vadd A e) rfl)

/-- The character is onto when the covering space is path connected. -/
theorem deckChar_surjective [PathConnectedSpace E] : Surjective (deckChar hp e) := fun a =>
  ⟨_, deckChar_loopBelow hp (PathConnectedSpace.somePath (a.toAdd +ᵥ e) e)⟩

section Presentation

variable {α ι : Type*} [DecidableEq α] {r : ι → FreeGroup α}
  {π : FreeGroup α →* FundamentalGroup X (p e)} (hπ : Surjective π)
  (hker : π.ker = Subgroup.normalClosure (range r))
  {N : Type*} [AddCommGroup N] [Module (AddMonoidAlgebra ℤ A) N]
  {Φ : N ≃+ relH ℤ (p ⁻¹' {p e})}
  (hΦ : ∀ (a : A) (m : N), Φ ((single a (1 : ℤ) : AddMonoidAlgebra ℤ A) • m) =
    (deckRel hp (p e) a).hom (Φ m))
  {f : (α → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] N}
  (hf : ∀ j, ∃ (a : A) (Γ : Path (a +ᵥ e) e), loopBelow hp Γ = π (FreeGroup.of j) ∧
    Φ (f (Pi.single j 1)) = pathRel ℤ (p ⁻¹' {p e}) Γ)

include hπ hker in
/-- The free differential of a word over the image of a loop in the commutator subgroup of the
fundamental group of the covering space is a combination of those of the relators. -/
theorem multiRow_mem_of_mem_commutator {g : FundamentalGroup E e}
    (hg : g ∈ commutator (FundamentalGroup E e)) {w : FreeGroup α}
    (hw : π w = FundamentalGroup.map ⟨p, hp.continuous⟩ e g) :
    multiRow ((deckChar hp e).comp π) w ∈ multiRel r ((deckChar hp e).comp π) := by
  let H : FundamentalGroup E e →*
      Multiplicative ((α → AddMonoidAlgebra ℤ A) ⧸ multiRel r ((deckChar hp e).comp π)) :=
    (multiKerToQuot r π (deckChar hp e) hπ hker).comp
      ((FundamentalGroup.map ⟨p, hp.continuous⟩ e).codRestrict (deckChar hp e).ker
        (map_mem_ker_deckChar hp))
  have h1 : H g = 1 := Abelianization.commutator_subset_ker H hg
  have h2 : π w ∈ (deckChar hp e).ker := hw ▸ map_mem_ker_deckChar hp g
  have h3 : (⟨FundamentalGroup.map ⟨p, hp.continuous⟩ e g, map_mem_ker_deckChar hp g⟩ :
      (deckChar hp e).ker) = ⟨π w, h2⟩ := Subtype.ext hw.symm
  have h4 : multiKerToQuot r π (deckChar hp e) hπ hker
      ⟨FundamentalGroup.map ⟨p, hp.continuous⟩ e g, map_mem_ker_deckChar hp g⟩ = 1 := h1
  rw [h3, multiKerToQuot_apply r π (deckChar hp e) hπ hker w h2] at h4
  exact (Submodule.Quotient.mk_eq_zero _).1 (congrArg Multiplicative.toAdd h4)

include hΦ hf hker hπ in
/-- The relations are the combinations of the free differentials of the relators. -/
theorem ker_eq_multiRel [Fintype α] [PathConnectedSpace E] :
    LinearMap.ker f = multiRel r ((deckChar hp e).comp π) := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.2 ?_)
  · have h1 : f v = 0 := hv
    have h2 := boundary_apply hp hΦ hf v
    rw [h1, map_zero, map_zero, zero_add] at h2
    have h3 : v ⬝ᵥ augVec ((deckChar hp e).comp π) = 0 :=
      fibreSum_injective hp e (h2.trans (map_zero _).symm)
    obtain ⟨w, hw, rfl⟩ := exists_multiRow_eq ((deckChar_surjective hp).comp hπ) v h3
    obtain ⟨a, Γ, h4, h5⟩ := exists_path_multiRow hp hΦ hf w
    have h6 : a = 0 := by
      have h7 := deckChar_loopBelow hp Γ
      rw [h4] at h7
      exact Multiplicative.ofAdd.injective (h7.symm.trans hw)
    subst h6
    rw [h1, map_zero] at h5
    have := totallyDisconnectedSpace_fibre hp e
    have h8 := mem_commutator_of_pathRel_eq_zero (B := p ⁻¹' {p e}) (mem_fibre e)
      (Γ.cast (zero_vadd A e).symm rfl) (by rw [pathRel_cast, ← h5])
    exact multiRow_mem_of_mem_commutator hp hπ hker h8 h4.symm
  · rintro _ ⟨i, rfl⟩
    obtain ⟨a, Γ, h4, h5⟩ := exists_path_multiRow hp hΦ hf (r i)
    have hri : π (r i) = 1 := by
      rw [← MonoidHom.mem_ker, hker]
      exact Subgroup.subset_normalClosure ⟨i, rfl⟩
    rw [hri] at h4
    have h6 : a = 0 := by
      have h7 := deckChar_loopBelow hp Γ
      rw [h4, map_one] at h7
      exact Multiplicative.ofAdd.injective h7.symm
    subst h6
    have h9 : loopBelow hp ((Path.refl e).cast (zero_vadd A e) rfl) = 1 := rfl
    rw [pathRel_eq_of_loopBelow_eq hp (h4.trans h9.symm), pathRel_cast,
      pathRel_refl ℤ (mem_fibre e), map_eq_zero_iff Φ Φ.injective] at h5
    exact h5

include hΦ hf hπ in
/-- The map of the presentation is onto. -/
theorem surjective_of_forall_path [Fintype α] [PathConnectedSpace E] : Surjective f := by
  intro m
  set χ := (deckChar hp e).comp π with hχ
  have hsurj : Surjective χ := (deckChar_surjective hp).comp hπ
  obtain ⟨q, hq⟩ := fibreSum_surjective hp e ((fibreBoundary (p e)).hom (Φ m))
  obtain ⟨ε, hε⟩ := exists_linearMap_pointClass_eq_one ℤ (X := p ⁻¹' {p e})
  let s : A → FreeGroup α := fun a => surjInv hsurj (Multiplicative.ofAdd a)
  have key : ∀ q : AddMonoidAlgebra ℤ A,
      liftRows (χ := χ) s q ⬝ᵥ augVec χ = q - ε (fibreSum hp e q) • 1 := by
    intro q
    induction q using AddMonoidAlgebra.induction_on with
    | of a =>
      rw [of_apply, toAdd_ofAdd, liftRows_single, multiRow_dotProduct_augVec, fibreSum_single]
      have h1 : χ (s a) = Multiplicative.ofAdd a := surjInv_eq hsurj _
      have h2 : ε (fibrePoint hp e a) = 1 := hε _
      rw [h1, h2, one_smul, toAdd_ofAdd]
    | add x y hx hy => rw [map_add, add_dotProduct, hx, hy, map_add, map_add, add_smul]; abel
    | smul n x hx =>
      rw [map_zsmul, smul_dotProduct, hx, map_zsmul, map_zsmul, smul_sub, smul_assoc]
  have h0 : ε ((fibreBoundary (p e)).hom (Φ m)) = 0 := augmentation_boundary_eq_zero ℤ ε hε _
  have h1 : liftRows (χ := χ) s q ⬝ᵥ augVec χ = q := by
    rw [key, hq, h0, zero_smul, sub_zero]
  have h2 := boundary_apply hp hΦ hf (liftRows (χ := χ) s q)
  rw [h1, hq, add_comm, ← map_add, ← map_add] at h2
  obtain ⟨γ, hγ⟩ := exists_loop_of_boundary_eq_zero (mem_fibre e) _ h2
  obtain ⟨w, hw⟩ := hπ (loopBelow hp (γ.cast (zero_vadd A e) rfl))
  obtain ⟨a, Γ, h4, h5⟩ := exists_path_multiRow hp hΦ hf w
  have h6 : a = 0 := by
    have h7 := deckChar_loopBelow hp Γ
    rw [h4, hw, deckChar_loopBelow] at h7
    exact (Multiplicative.ofAdd.injective h7).symm
  subst h6
  rw [pathRel_eq_of_loopBelow_eq hp (h4.trans hw), pathRel_cast, hγ] at h5
  refine ⟨multiRow χ w - liftRows (χ := χ) s q, ?_⟩
  rw [map_sub, Φ.injective h5, add_sub_cancel_right]

include hΦ hπ hker in
/-- A module that is the homology of the covering space relative to a fibre, the group of covering
transformations acting through `ℤ[A]`, is presented by the matrix of the free differentials of the
relators. -/
theorem exists_presentation_of_equiv [Fintype α] [PathConnectedSpace E] :
    ∃ f : (α → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] N, Surjective f ∧
      LinearMap.ker f = multiRel r ((deckChar hp e).comp π) := by
  choose a Γ h using fun j => exists_loopBelow_eq hp (π (FreeGroup.of j))
  let f : (α → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] N :=
    Fintype.linearCombination (AddMonoidAlgebra ℤ A)
      fun j => Φ.symm (pathRel ℤ (p ⁻¹' {p e}) (Γ j))
  have hf : ∀ j, ∃ (a : A) (Γ : Path (a +ᵥ e) e), loopBelow hp Γ = π (FreeGroup.of j) ∧
      Φ (f (Pi.single j 1)) = pathRel ℤ (p ⁻¹' {p e}) Γ := fun j => ⟨a j, Γ j, h j, by
    rw [Fintype.linearCombination_apply_single, one_smul, AddEquiv.apply_symm_apply]⟩
  exact ⟨f, surjective_of_forall_path hp hπ hΦ hf, ker_eq_multiRel hp hπ hker hΦ hf⟩

end Presentation

/-! ### The module -/

/-- The first homology of the covering space relative to the fibre of the point `x`. -/
@[nolint unusedArguments]
def FibreModule (_ : IsAddQuotientCoveringMap p A) (x : X) : Type :=
  relH ℤ (p ⁻¹' {x})

instance (x : X) : AddCommGroup (FibreModule hp x) :=
  inferInstanceAs (AddCommGroup (relH ℤ (p ⁻¹' {x})))

/-- The covering transformations as endomorphisms of the homology relative to a fibre. -/
def deckHom (x : X) : Multiplicative A →* Module.End ℤ (relH ℤ (p ⁻¹' {x})) where
  toFun a := (deckRel hp x a.toAdd).hom
  map_one' := by
    have h : deck hp 0 = ContinuousMap.id E := ContinuousMap.ext fun y => zero_vadd A y
    have h1 := (relativeHomology.map_congr ℤ h (subset_univ (p ⁻¹' {x})) (subset_univ _)
      (mapsTo_univ _ univ) (mapsTo_deck hp x 0) (mapsTo_univ _ univ) (mapsTo_id _) 1).trans
      (relativeHomology.map_id ℤ _ _ _ 1)
    exact congrArg ModuleCat.Hom.hom h1
  map_mul' a b := by
    have h : deck hp (a.toAdd + b.toAdd) = (deck hp a.toAdd).comp (deck hp b.toAdd) :=
      ContinuousMap.ext fun y => add_vadd a.toAdd b.toAdd y
    have h1 := (relativeHomology.map_congr ℤ h (subset_univ (p ⁻¹' {x})) (subset_univ _)
      (mapsTo_univ _ univ) (mapsTo_deck hp x _) (mapsTo_univ _ univ)
      ((mapsTo_deck hp x a.toAdd).comp (mapsTo_deck hp x b.toAdd)) 1).trans
      (relativeHomology.map_comp ℤ (deck hp b.toAdd) (deck hp a.toAdd) _
        (subset_univ (p ⁻¹' {x})) _ (mapsTo_univ _ univ) (mapsTo_deck hp x b.toAdd)
        (mapsTo_univ _ univ) (mapsTo_deck hp x a.toAdd) 1)
    exact congrArg ModuleCat.Hom.hom h1

/-- The homology relative to a fibre is a module over `ℤ[A]`: the basis element `a` acts by the
covering transformation of `a`. -/
instance (x : X) : Module (AddMonoidAlgebra ℤ A) (FibreModule hp x) :=
  Module.compHom (relH ℤ (p ⁻¹' {x}))
    (AddMonoidAlgebra.lift ℤ (Module.End ℤ (relH ℤ (p ⁻¹' {x}))) A (deckHom hp x)).toRingHom

/-- The action of a basis element. -/
theorem single_smul (x : X) (a : A) (m : FibreModule hp x) :
    (single a (1 : ℤ) : AddMonoidAlgebra ℤ A) • m = (deckRel hp x a).hom m := by
  change AddMonoidAlgebra.lift ℤ (Module.End ℤ (relH ℤ (p ⁻¹' {x}))) A (deckHom hp x)
    (single a 1) m = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- **The Alexander matrix presents the homology relative to a fibre.**  Let the fundamental group
of the base at `p e` be presented by finitely many generators and relators `r`.  The module is the
quotient of a free module on the generators by the free differentials of the relators, read in
`ℤ[A]` along the character `deckChar`. -/
theorem exists_presentation {α ι : Type*} [DecidableEq α] [Fintype α] [PathConnectedSpace E]
    {r : ι → FreeGroup α} {π : FreeGroup α →* FundamentalGroup X (p e)} (hπ : Surjective π)
    (hker : π.ker = Subgroup.normalClosure (range r)) :
    ∃ f : (α → AddMonoidAlgebra ℤ A) →ₗ[AddMonoidAlgebra ℤ A] FibreModule hp (p e), Surjective f ∧
      LinearMap.ker f = Submodule.span (AddMonoidAlgebra ℤ A)
        (range (multiMatrix r ((deckChar hp e).comp π))) :=
  exists_presentation_of_equiv hp hπ hker (N := FibreModule hp (p e))
    (Φ := AddEquiv.refl (relH ℤ (p ⁻¹' {p e}))) (single_smul hp (p e))

end Checks.FibreHomology
