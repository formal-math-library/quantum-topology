/-
The graded Lie algebra of a filtered monoid with a multiplicative invariant in diagrams.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Graded
import Canon.FiniteTypeFoundations.CylinderLie.Statements
import Canon.Lemmas.FiniteTypeFoundations.SymplecticJacobi.Grading

/-!
# Assembly of the isomorphism of graded Lie algebras

An invariant `Z` of homology cylinders which is multiplicative for the product of diagrams and
which starts in degree `k` on `C[k]` gives a linear map on the rational graded Lie algebra.  It
carries the commutators to the bracket, and it is bijective when surgery maps onto every degree
invert it.

## Main results

* `FiniteTypeFoundations.CylinderLie.component_eq_of_rel`: congruent elements have equal terms.
* `FiniteTypeFoundations.CylinderLie.exists_equiv_of_pieces`: the isomorphism.
-/

open scoped TensorProduct commutatorElement

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

open SymplecticJacobi

variable {g : ℕ} {T : CongruenceFiltration (Cylinder g)}
  {ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ}
  {Z : Cylinder g → Series (RationalHomology g)}

section terms

variable
    (hzero : ∀ (k : ℕ+) x, T.rel k x 1 →
      (Z x).component 0 = Space.emptyDiagram (RationalHomology g) ∧
        ∀ j : ℕ, 1 ≤ j → j < (k : ℕ) → (Z x).component j = 0)
    (hmul : ∀ x y n, (Z (x * y)).component n = ∑ i ∈ Finset.range (n + 1),
      Space.star ω ((Z x).component i) ((Z y).component (n - i)))

include hzero hmul

/-- Elements congruent modulo `Y_{n+1}` and trivial modulo `Y_1` have the same terms up to the
degree `n`: both are inverted there by one element. -/
theorem component_eq_of_rel (n : ℕ) {x y : Cylinder g} (hy : T.rel 1 y 1)
    (h : T.rel (n + 1) x y) : ∀ j ≤ n, (Z x).component j = (Z y).component j := by
  rcases n.eq_zero_or_pos with rfl | hn
  · intro j hj
    obtain rfl := Nat.le_zero.1 hj
    rw [(hzero 1 x ((T.rel 1).trans (by simpa using h) hy)).1, (hzero 1 y hy).1]
  obtain ⟨k, rfl⟩ : ∃ k : ℕ+, (k : ℕ) = n := ⟨⟨n, hn⟩, rfl⟩
  obtain ⟨w, hw⟩ := CongruenceFiltration.Aux.unitsMk_surjective T k (T.unitsMk k y)⁻¹
  have hyw : T.rel ((k : ℕ) + 1) (y * w) 1 :=
    CongruenceFiltration.Aux.unitsMk_eq_iff.1 (by rw [map_mul, hw, mul_inv_cancel, map_one])
  have hxw : T.rel ((k : ℕ) + 1) (x * w) 1 :=
    (T.rel _).trans ((T.rel _).mul h ((T.rel _).refl w)) hyw
  have hle : T.rel ((k : ℕ) + 1) ≤ T.rel 1 := T.rel_antitone (by omega)
  have hw1 : T.rel 1 w 1 := by
    have h1 := (T.rel 1).mul hy ((T.rel 1).refl w)
    rw [one_mul] at h1
    exact (T.rel 1).trans ((T.rel 1).symm h1) (hle hyw)
  have key : ∀ u, T.rel ((k : ℕ) + 1) (u * w) 1 → ∀ j ≤ (k : ℕ),
      ∑ i ∈ Finset.range (j + 1), Space.star ω ((Z u).component i) ((Z w).component (j - i)) =
        if j = 0 then Space.emptyDiagram (RationalHomology g) else 0 := fun u hu j hj => by
    have hu' := hzero ⟨(k : ℕ) + 1, Nat.succ_pos _⟩ _ hu
    rw [← hmul]
    split_ifs with h0
    · rw [h0, hu'.1]
    · exact hu'.2 j (by omega) (show j < (k : ℕ) + 1 by omega)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have e := (key x hxw j hj).trans (key y hyw j hj).symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, (hzero 1 w hw1).1,
      Space.star_emptyDiagram_right, Space.star_emptyDiagram_right,
      Finset.sum_congr rfl fun i hi => by
        rw [ih i (Finset.mem_range.1 hi) ((Finset.mem_range.1 hi).le.trans hj)]] at e
    exact add_left_cancel e

/-- The degree `k` term is additive on `C[k]`. -/
theorem component_mul_eq_add (k : ℕ+) {x y : Cylinder g} (hx : T.rel k x 1) (hy : T.rel k y 1) :
    (Z (x * y)).component k = (Z x).component k + (Z y).component k := by
  obtain ⟨hx0, hx'⟩ := hzero k x hx
  obtain ⟨hy0, hy'⟩ := hzero k y hy
  have h0 : (0 : ℕ) ≠ k := k.pos.ne
  rw [hmul, Finset.sum_eq_add 0 (k : ℕ) h0 ?_ (by simp) (by simp), hx0, Nat.sub_zero, Nat.sub_self,
    hy0, Space.star_emptyDiagram_left, Space.star_emptyDiagram_right, add_comm]
  rintro i hi ⟨hi0, hik⟩
  rw [hx' i (by omega) (by have := Finset.mem_range.1 hi; omega), map_zero, LinearMap.zero_apply]

/-- The commutator of `C[i]` and `C[j]` has the bracket of the terms in degree `i + j`. -/
theorem component_eq_bracket_of_rel (i j : ℕ+) {x y c : Cylinder g} (hx : T.rel i x 1)
    (hy : T.rel j y 1) (hc : T.rel (i + j : ℕ+) c 1)
    (h : T.rel (((i + j : ℕ+) : ℕ) + 1) (x * y) (c * (y * x))) :
    (Z c).component (i + j : ℕ+) =
      Space.bracket ω ((Z x).component i) ((Z y).component j) := by
  have hi := i.pos
  have hj := j.pos
  have hle : ∀ (m : ℕ+) (u : Cylinder g), T.rel m u 1 → T.rel 1 u 1 := fun m _ h =>
    T.rel_antitone m.pos h
  have h1 : T.rel 1 (c * (y * x)) 1 := by
    simpa using (T.rel 1).mul (hle _ _ hc) ((T.rel 1).mul (hle _ _ hy) (hle _ _ hx))
  have e := component_eq_of_rel hzero hmul ((i + j : ℕ+) : ℕ) h1 h _ le_rfl
  obtain ⟨hc0, hc'⟩ := hzero _ c hc
  -- only the extreme terms and one product survive
  have key : ∀ (p q : ℕ+) (u v : Cylinder g), T.rel p u 1 → T.rel q v 1 →
      (Z (u * v)).component ((p : ℕ) + q) = (Z v).component ((p : ℕ) + q) +
        (Z u).component ((p : ℕ) + q) + Space.star ω ((Z u).component p) ((Z v).component q) := by
    intro p q u v hu hv
    obtain ⟨hu0, hu'⟩ := hzero p u hu
    obtain ⟨hv0, hv'⟩ := hzero q v hv
    have hp := p.pos
    have hq := q.pos
    rw [hmul, ← Finset.sum_subset (s₁ := {0, (p : ℕ) + q, (p : ℕ)})
      (by simp [Finset.insert_subset_iff]) ?_]
    · rw [Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega), hu0, Nat.sub_zero,
        Nat.sub_self, hv0, Space.star_emptyDiagram_left, Space.star_emptyDiagram_right,
        Nat.add_sub_cancel_left, add_assoc]
    intro a ha hna
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hna
    rw [Finset.mem_range] at ha
    rcases lt_or_gt_of_ne hna.2.2 with hlt | hgt
    · rw [hu' a (by omega) hlt, map_zero, LinearMap.zero_apply]
    · rw [hv' _ (by omega) (by omega), map_zero]
  have hxy := key i j x y hx hy
  have hyx := key j i y x hy hx
  rw [add_comm (j : ℕ) i] at hyx
  rw [PNat.add_coe] at e hc' ⊢
  rw [hmul c, Finset.sum_eq_add 0 ((i : ℕ) + j) (by omega) ?_ (by simp) (by simp), hc0,
    Nat.sub_zero, Nat.sub_self, Space.star_emptyDiagram_left,
    (hzero 1 (y * x) (by simpa using (T.rel 1).mul (hle _ _ hy) (hle _ _ hx))).1,
    Space.star_emptyDiagram_right, hxy, hyx] at e
  swap
  · rintro a ha ⟨ha0, hak⟩
    rw [hc' a (by omega) (by have := Finset.mem_range.1 ha; omega), map_zero, LinearMap.zero_apply]
  rw [Space.bracket_apply]
  linear_combination (norm := module) -e

end terms

/-- The classes span the rational graded algebra. -/
theorem span_rationalClass_eq_top (T : CongruenceFiltration (Cylinder g)) :
    ⨆ k : ℕ+, Submodule.span ℚ {u | ∃ x hx, u = rationalPieceClass T k x hx} = ⊤ := by
  rw [eq_top_iff]
  intro u hu
  clear hu
  induction u using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add u v hu hv => exact add_mem hu hv
  | tmul r a =>
    induction a using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero]; exact zero_mem _
    | add a b ha hb => rw [TensorProduct.tmul_add]; exact add_mem ha hb
    | of k a =>
      obtain ⟨x, hxa, hx⟩ := (Additive.toMul a).2
      have he : (r ⊗ₜ[ℤ] DirectSum.of (fun n => Additive (T.gradedPiece n)) k a :
          ℚ ⊗[ℤ] T.AssociatedGraded) = (r • rationalPieceClass T k x hx :
              RationalAssociatedGraded T) := by
        have hg : pieceClass T k x hx = DirectSum.of (fun n => Additive (T.gradedPiece n)) k a :=
          congrArg (DirectSum.of (fun n => Additive (T.gradedPiece n)) k)
            (congrArg Additive.ofMul (Subtype.ext hxa))
        rw [← hg]
        exact ((TensorProduct.smul_tmul' r (1 : ℚ) (pieceClass T k x hx)).trans
          (by rw [smul_eq_mul, mul_one])).symm
      exact he ▸ Submodule.smul_mem _ r
        (Submodule.mem_iSup_of_mem k (Submodule.subset_span ⟨x, hx, rfl⟩))

/-- The connected diagrams are the sum of their parts of positive degree. -/
theorem connected_eq_iSup_pnat (H : Type) [AddCommGroup H] [Module ℚ H] :
    Space.connected H = ⨆ k : ℕ+, Space.connectedPart H k := by
  refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun k => le_iSup (Space.connectedPart H) k)
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Space.connectedPart_zero_eq_bot]
    exact bot_le
  · exact le_iSup (fun k : ℕ+ => Space.connectedPart H k) ⟨n, hn⟩

/-- **The isomorphism of graded Lie algebras**, from the properties of the invariant and the
surgery maps of the degrees. -/
theorem exists_equiv_of_pieces {N : ℕ+ → Type*} [∀ k, AddCommGroup (N k)] [∀ k, Module ℚ (N k)]
    (T : CongruenceFiltration (Cylinder g))
    (ω : RationalHomology g →ₗ[ℚ] RationalHomology g →ₗ[ℚ] ℚ)
    (Z : Cylinder g → Series (RationalHomology g))
    (hconn : ∀ (k : ℕ+) x, T.rel k x 1 →
      (Z x).component k ∈ Space.connectedPart (RationalHomology g) k)
    (hzero : ∀ (k : ℕ+) x, T.rel k x 1 →
      (Z x).component 0 = Space.emptyDiagram (RationalHomology g) ∧
        ∀ j : ℕ, 1 ≤ j → j < (k : ℕ) → (Z x).component j = 0)
    (hmul : ∀ x y n, (Z (x * y)).component n = ∑ i ∈ Finset.range (n + 1),
      Space.star ω ((Z x).component i) ((Z y).component (n - i)))
    (ψ : ∀ k : ℕ+, N k → SymplecticJacobi.Space (RationalHomology g))
    (hψ : ∀ k, Set.BijOn (ψ k) Set.univ
      (Space.connectedPart (RationalHomology g) k :
        Set (SymplecticJacobi.Space (RationalHomology g))))
    (S : ∀ k : ℕ+, N k →ₗ[ℚ] RationalAssociatedGraded T)
    (hS : ∀ k : ℕ+, LinearMap.range (S k) =
      Submodule.span ℚ {u | ∃ x hx, u = rationalPieceClass T k x hx})
    (hval : ∀ (k : ℕ+) (e : RationalAssociatedGraded T →ₗ[ℚ]
        SymplecticJacobi.Space (RationalHomology g)),
      (∀ x hx, e (rationalPieceClass T k x hx) = (Z x).component k) → ∀ d, e (S k d) = ψ k d) :
    ∃ e : RationalAssociatedGraded T ≃ₗ[ℚ] Space.connected (RationalHomology g),
      (∀ (k : ℕ+) (x : Cylinder g) (hx : T.rel k x 1),
        (e (rationalPieceClass T k x hx) : SymplecticJacobi.Space (RationalHomology g)) =
          (Z x).component k) ∧
      ∀ a b : RationalAssociatedGraded T,
        (e (associatedBracket T a b) : SymplecticJacobi.Space (RationalHomology g)) =
          Space.bracket ω (e a : SymplecticJacobi.Space (RationalHomology g))
            (e b : SymplecticJacobi.Space (RationalHomology g)) := by
  -- the map on a degree of the graded ring
  have hwell : ∀ (k : ℕ+) {x y : Cylinder g}, T.rel k x 1 → T.rel k y 1 →
      T.unitsMk k x = T.unitsMk k y → (Z x).component k = (Z y).component k :=
    fun k x y _ hy h => component_eq_of_rel hzero hmul k (T.rel_antitone k.pos hy)
      (CongruenceFiltration.Aux.unitsMk_eq_iff.1 h) _ le_rfl
  let p : ∀ k : ℕ+, Additive (T.gradedPiece k) →+ SymplecticJacobi.Space (RationalHomology g) :=
    fun k =>
    AddMonoidHom.mk' (fun a => (Z a.toMul.2.choose).component k) fun a b => by
      obtain ⟨ha, ha'⟩ := a.toMul.2.choose_spec
      obtain ⟨hb, hb'⟩ := b.toMul.2.choose_spec
      obtain ⟨hab, hab'⟩ := (a + b).toMul.2.choose_spec
      rw [← component_mul_eq_add hzero hmul k ha' hb']
      refine hwell k hab' (by simpa using (T.rel k).mul ha' hb') ?_
      rw [hab, map_mul, ha, hb]
      rfl
  let e₀ : RationalAssociatedGraded T →ₗ[ℚ] SymplecticJacobi.Space (RationalHomology g) :=
    LinearMap.liftBaseChange ℚ (DirectSum.toAddMonoid p).toIntLinearMap
  have he₀ : ∀ (k : ℕ+) x (hx : T.rel k x 1), e₀ (rationalPieceClass T k x hx) =
      (Z x).component k := by
    intro k x hx
    show LinearMap.liftBaseChange ℚ (DirectSum.toAddMonoid p).toIntLinearMap
      ((1 : ℚ) ⊗ₜ[ℤ] pieceClass T k x hx) = _
    rw [LinearMap.liftBaseChange_tmul, one_smul]
    show DirectSum.toAddMonoid p (DirectSum.of _ k _) = _
    rw [DirectSum.toAddMonoid_of]
    obtain ⟨hc, hc'⟩ := (⟨T.unitsMk k x, x, rfl, hx⟩ : T.gradedPiece k).2.choose_spec
    exact hwell k hc' hx hc
  -- the sums over the degrees
  classical
  let Sall : (DirectSum ℕ+ N) →ₗ[ℚ] RationalAssociatedGraded T := DirectSum.toModule ℚ ℕ+ _ S
  have hsurj : LinearMap.range Sall = ⊤ := by
    rw [eq_top_iff, ← span_rationalClass_eq_top T]
    refine iSup_le fun k => ?_
    rw [← hS k]
    rintro _ ⟨d, rfl⟩
    exact ⟨DirectSum.lof ℚ ℕ+ N k d, DirectSum.toModule_lof ℚ k d⟩
  have hev : ∀ k d, e₀ (S k d) = ψ k d := fun k => hval k e₀ (he₀ k)
  have hdeg : ∀ (k : ℕ+) d, ψ k d ∈ Space.degreePart (RationalHomology g) k := fun k d =>
    Space.connectedPart_le_degreePart _ ((hψ k).mapsTo (Set.mem_univ d))
  have hproj : ∀ (k : ℕ+) (u : DirectSum ℕ+ N),
      Space.degreeProj (k : ℕ) (e₀ (Sall u)) = ψ k (u k) := by
    intro k u
    induction u using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, DirectSum.zero_apply, ← hev, map_zero, map_zero]
    | add u v hu hv =>
      rw [map_add, map_add, map_add, hu, hv, DirectSum.add_apply, ← hev, ← hev, ← hev,
        map_add, map_add]
    | of j d =>
      rw [show Sall (DirectSum.of N j d) = S j d from DirectSum.toModule_lof ℚ j d, hev,
        Space.degreeProj_of_mem _ (hdeg j d)]
      by_cases h : j = k
      · subst h
        rw [if_pos rfl, DirectSum.of_eq_same]
      · rw [if_neg fun h' => h (PNat.coe_injective h'), DirectSum.of_eq_of_ne _ _ _ (Ne.symm h),
          ← hev, map_zero, map_zero]
  have hker : Function.Injective e₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    obtain ⟨u, rfl⟩ := LinearMap.range_eq_top.1 hsurj v
    have : u = 0 := DFinsupp.ext fun k => (hψ k).injOn (Set.mem_univ _) (Set.mem_univ _) (by
      rw [← hproj k u, hv, map_zero, ← hev]
      exact ((congrArg e₀ (map_zero (S k))).trans (map_zero e₀)).symm)
    rw [this, map_zero]
  have hrange : LinearMap.range e₀ = Space.connected (RationalHomology g) := by
    rw [connected_eq_iSup_pnat]
    refine le_antisymm ?_ (iSup_le fun k y hy => ?_)
    · rw [LinearMap.range_eq_map, ← span_rationalClass_eq_top T, Submodule.map_iSup]
      refine iSup_mono fun k => ?_
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [he₀]
      exact hconn k x hx
    · obtain ⟨d, -, rfl⟩ := (hψ k).surjOn hy
      exact ⟨S k d, hev k d⟩
  refine ⟨(LinearEquiv.ofInjective e₀ hker).trans (LinearEquiv.ofEq _ _ hrange), he₀,
    fun a b => ?_⟩
  show e₀ (associatedBracket T a b) = Space.bracket ω (e₀ a) (e₀ b)
  -- bilinearity reduces the bracket to the classes
  have hgen : Submodule.span ℚ {u | ∃ k x hx, u = rationalPieceClass T k x hx} = ⊤ := by
    rw [eq_top_iff, ← span_rationalClass_eq_top T]
    exact iSup_le fun k => Submodule.span_mono fun u ⟨x, hx, hu⟩ => ⟨k, x, hx, hu⟩
  refine LinearMap.congr_fun₂ (f := (associatedBracket T).compr₂ e₀)
    (g := (Space.bracket ω).compl₁₂ e₀ e₀) ?_ a b
  refine LinearMap.ext_on hgen ?_
  rintro _ ⟨i, x, hx, rfl⟩
  refine LinearMap.ext_on hgen ?_
  rintro _ ⟨j, y, hy, rfl⟩
  obtain ⟨c, hc, hcn⟩ := CongruenceFiltration.Aux.Deep.commutatorElement
    (⟨x, rfl, hx⟩ : CongruenceFiltration.Aux.Deep T (i + j) i _)
    (⟨y, rfl, hy⟩ : CongruenceFiltration.Aux.Deep T (i + j) j _)
  have hcl : associatedBracket T (rationalPieceClass T i x hx) (rationalPieceClass T j y hy) =
      rationalPieceClass T (i + j) c hcn := by
    show ⁅((1 : ℚ) ⊗ₜ[ℤ] pieceClass T i x hx), ((1 : ℚ) ⊗ₜ[ℤ] pieceClass T j y hy)⁆ =
      (1 : ℚ) ⊗ₜ[ℤ] pieceClass T (i + j) c hcn
    rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
    show (1 : ℚ) ⊗ₜ[ℤ] T.bracketHom (pieceClass T i x hx) (pieceClass T j y hy) = _
    rw [pieceClass, pieceClass, CongruenceFiltration.Aux.bracketHom_of_of]
    refine congrArg _ (congrArg _ (congrArg Additive.ofMul (Subtype.ext ?_)))
    exact (CongruenceFiltration.Aux.coe_gradedBracket _ _ rfl hx rfl).trans hc.symm
  show e₀ (associatedBracket T (rationalPieceClass T i x hx) (rationalPieceClass T j y hy)) =
    Space.bracket ω (e₀ (rationalPieceClass T i x hx)) (e₀ (rationalPieceClass T j y hy))
  rw [hcl, he₀, he₀, he₀]
  refine component_eq_bracket_of_rel hzero hmul i j hx hy hcn ?_
  refine CongruenceFiltration.Aux.unitsMk_eq_iff.1 ?_
  rw [map_mul, map_mul, map_mul, hc, commutatorElement_def]
  group

end FiniteTypeFoundations.CylinderLie

end
