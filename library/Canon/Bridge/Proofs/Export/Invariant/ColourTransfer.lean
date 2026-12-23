/-
Link values in an arbitrary colour in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumLie.StrongKirby

/-!
# Values in an arbitrary colour in the two parts of the library

A colour of this library, with coefficients in the Laurent polynomials, matches a colour of the
older one at a parameter when its coefficient at the module of `-w₀ g` evaluates to the older
coefficient at the Weyl module of `g`. Then the invariants of closed braids in these colours agree,
so a strong Kirby colour of the older part of the library is one here and the surgery quotients agree.

## Main statements

* `Export.isStrongKirbyColor_of_isStrongKirbyColour`
* `Export.exists_isKirbyColourValue_quotient`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric QuantumGroup QuantumInvariant WRT.Lie Function Real Set

namespace Export

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ζ : ℂˣ} {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I} {Ω : (I → ℤ) → RatFunc ℂ}
  {Ω' : Canon.CartanDatum.Colour I ℂ}

/-- The coefficients of a colour of this library evaluate at `ζ` to those of a colour of the
older one, on finitely many weights outside which both vanish and which are colours of the module:
bookkeeping for transfers. -/
def ColourMatches (C : CartanDatum I) (ζ : ℂˣ) (col : Fin N → I → ℤ) (w₀ : List I)
    (Ω : (I → ℤ) → RatFunc ℂ) (Ω' : Canon.CartanDatum.Colour I ℂ) : Prop :=
  ∃ S : Finset (I → ℕ), Ω'.support ⊆ S ∧
    (∀ g ∈ S, (-C.weightWord w₀ fun i => (g i : ℤ)) ∈ Set.range col) ∧
    (∀ μ, Ω μ ≠ 0 → ∃ g ∈ S, (-C.weightWord w₀ fun i => (g i : ℤ)) = μ) ∧
    ∀ g ∈ S, Ω (-C.weightWord w₀ fun i => (g i : ℤ)) ∈ laurentRing ℂ ∧
      RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (Ω (-C.weightWord w₀ fun i => (g i : ℤ))) = Ω' g

/-- A word in matching colours has the same value in both parts of the library. -/
theorem isColourValue_value (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hd : ∃ i, C.d i = 1) (h : ColourMatches C ζ col w₀ Ω Ω')
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    C.toOther.IsColourValue ζ (Canon.BraidGroup.ofWord w) (ReshetikhinTuraev.Component.mk w)
      (fun _ => Ω')
      (IsStrongKirbyColor.value C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) Ω w) := by
  obtain ⟨S, hS, hSr, hω, hωΩ⟩ := h
  exact isColourValue_eval_braidValue hρ hw₀ hd w ζ _ (fun _ => S) (fun _ => hS) (fun _ => hSr) _
    (fun _ => hω) fun _ => hωΩ

/-- The unknots framed `±1` in matching colours have the same values in both parts of the library. -/
theorem isColourValue_value_kink (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hd : ∃ i, C.d i = 1) (h : ColourMatches C ζ col w₀ Ω Ω')
    (ε : ℤˣ) :
    C.toOther.IsColourValue ζ (Canon.BraidGroup.σ (n := 2) 0 ^ (ε : ℤ)) (fun _ => ())
      (fun _ : Unit => Ω')
      (IsStrongKirbyColor.value C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) Ω
        ([(0, decide (ε = 1))] : List (Fin (2 - 1) × Bool))) := by
  have hD := C.isFiniteType_toOther (CartanDatum.IsLongestWord.isFiniteType C hw₀)
  set w : List (Fin (2 - 1) × Bool) := [(0, decide (ε = 1))] with hw
  have h1 : ∀ c c' : ReshetikhinTuraev.Component w, c = c' := by
    intro c c'
    obtain ⟨a, rfl⟩ := ReshetikhinTuraev.Component.mk_surjective w c
    obtain ⟨a', rfl⟩ := ReshetikhinTuraev.Component.mk_surjective w c'
    exact Braid.component_kink_eq _ a a'
  let e : ReshetikhinTuraev.Component w ≃ Unit :=
    ⟨fun _ => (), fun _ => ReshetikhinTuraev.Component.mk w 0, fun c => h1 _ c, fun _ => rfl⟩
  have hσ : Canon.BraidGroup.ofWord w = Canon.BraidGroup.σ (n := 2) 0 ^ (ε : ℤ) := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp [hw, Canon.BraidGroup.ofWord, Canon.BraidGroup.σ]
    · exact (zpow_one _).symm
    · exact (zpow_neg_one _).symm
  have h' := (isColourValue_value hρ hw₀ hd h w).rename hD e
  rw [hσ] at h'
  exact h'

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {e : Fin m → ReshetikhinTuraev.Component w}

/-- A framed closure is a framed link of space with the same value in matching colours. -/
theorem exists_isLinkColourValue_value (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hd : ∃ i, C.d i = 1) (h : ColourMatches C ζ col w₀ Ω Ω')
    (hcl : Braid.IsFramedClosure w L e) :
    ∃ (F : Canon.SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents),
      L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere ∧
        C.toOther.IsLinkColourValue ζ F (fun _ => Ω')
          (IsStrongKirbyColor.value C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) Ω w) := by
  have hD := C.isFiniteType_toOther (CartanDatum.IsLongestWord.isFiniteType C hw₀)
  obtain ⟨L₀, v, hv, g, hiso, hlab, heg, hfr⟩ := hcl.exists_isLabelledClosure
  refine ⟨⟨L₀.toPeriodOne, v, hv⟩, Equiv.refl (Fin m),
    Knot.IntFramedLink.isotopicB_of_toLink ?_ fun i => hfr i, hD, n, _, g, hlab, ?_⟩
  · refine hiso.trans (Knot.Link.IsotopicB.of_eq ?_)
    exact (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀)).symm
  · have h' := (isColourValue_value hρ hw₀ hd h w).rename hD
      (Equiv.ofBijective e hcl.bijective).symm
    have hcomp : (Equiv.ofBijective e hcl.bijective).symm ∘ ReshetikhinTuraev.Component.mk w = g :=
      funext fun p => (Equiv.symm_apply_eq _).2 (heg p).symm
    rw [hcomp] at h'
    exact h'

/-- A module among the colours is that of the Weyl module of a weight of the older part of the library. -/
theorem exists_weight_eq (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) {μ : I → ℤ} (hμ : μ ∈ Set.range col) :
    ∃ g : I → ℕ, (-C.weightWord w₀ fun i => (g i : ℤ)) = μ := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  obtain ⟨b, rfl⟩ := hμ
  exact ⟨fun i => (col b (σ.symm i)).toNat, funext fun i => by
    simpa [hσ] using hρ.nonneg (QuantumInvariant.pow_index_pow_ne_one C ratParam hC
      not_isOfFinOrder_ratFuncX) b i⟩

/-- A module among the colours with weight in the root lattice is that of a root colour of the
older part of the library. -/
theorem exists_weight_eq_of_mem_range (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (β : I → ℤ) (hβ : C.toWeight β ∈ Set.range col) :
    ∃ g : I → ℕ, (-C.weightWord w₀ fun i => (g i : ℤ)) = C.toWeight β ∧
      C.toOther.IsRootColour (Finsupp.single g (1 : ℂ)) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_weightWord_apply C hw₀
  obtain ⟨g, hg⟩ := exists_weight_eq hρ hw₀ hβ
  refine ⟨g, hg, fun x hx => ?_⟩
  obtain rfl : x = g := by simpa using Finsupp.support_single_subset hx
  refine (C.mem_range_rootHom_toOther_iff _).2
    ⟨(-C.wordProd w₀.reverse (Finsupp.equivFunOnFinite.symm β) : I →₀ ℤ), ?_⟩
  funext i
  rw [Finsupp.coe_neg, CartanDatum.toWeight_neg, Pi.neg_apply, C.toWeight_wordProd,
    Finsupp.coe_equivFunOnFinite_symm]
  have h := hσ (C.weightWord w₀.reverse (C.toWeight β)) (σ.symm i)
  rw [C.weightWord_weightWord_reverse, σ.apply_symm_apply] at h
  have hgi := congrFun hg (σ.symm i)
  simp only [Pi.neg_apply, hσ, σ.apply_symm_apply, neg_neg] at hgi
  linarith

/-- A framed closure whose component `j` carries one of two matching colours and whose other
components carry one module each is a framed link of space with the value of these colours. -/
theorem exists_isLinkColourValue_update (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hd : ∃ i, C.d i = 1) (h : ColourMatches C ζ col w₀ Ω Ω')
    (hcl : Braid.IsFramedClosure w L e) (j : Fin m) (μs : Fin m → I → ℤ)
    (g : Fin m → I → ℕ)
    (hg : ∀ c, c ≠ j → (-C.weightWord w₀ fun i => (g c i : ℤ)) = μs c)
    (hμs : ∀ c, c ≠ j → μs c ∈ Set.range col) :
    ∃ (F : Canon.SpatialFramedLink) (a : Fin m ≃ Fin F.numComponents),
      L.toLink.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere.toLink ∧
        (∀ k, L.framing k = F.framingNumber (a k)) ∧
          C.toOther.IsLinkColourValue ζ F
            (update (fun c => Finsupp.single (g c) (1 : ℂ)) j Ω' ∘ a.symm)
            (colouredValue C (ζ : ℂ) ρ col w₀ w e fun c =>
              if c = j then Ω else Pi.single (μs c) 1) := by
  classical
  have hD := C.isFiniteType_toOther (CartanDatum.IsLongestWord.isFiniteType C hw₀)
  obtain ⟨S, hS, hSr, hω, hωΩ⟩ := h
  set κ : Fin m → (I → ℤ) → RatFunc ℂ := fun c =>
    if c = j then Ω else Pi.single (μs c) 1 with hκdef
  set Γ : Fin m → Canon.CartanDatum.Colour I ℂ :=
    update (fun c => Finsupp.single (g c) (1 : ℂ)) j Ω' with hΓdef
  let T : Fin m → Finset (I → ℕ) := update (fun c => {g c}) j S
  obtain ⟨L₀, v, hv, g', hiso, hlab, heg, hfr⟩ := hcl.exists_isLabelledClosure
  refine ⟨⟨L₀.toPeriodOne, v, hv⟩, Equiv.refl (Fin m), ?_, fun i => (hfr i).symm, hD, n, _, g',
    hlab, ?_⟩
  · refine hiso.trans (Knot.Link.IsotopicB.of_eq ?_)
    exact (congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀)).symm
  · set q := Equiv.ofBijective e hcl.bijective
    have hsum : ∀ k μ, (∑ a, if e a = k then κ a μ else 0) = κ (q.symm k) μ := fun k μ => by
      rw [Finset.sum_eq_single (q.symm k) (fun a _ (ha : a ≠ q.symm k) => if_neg
        fun (hc : e a = k) => ha ((Equiv.eq_symm_apply q).2 hc))
        fun hn => (hn (Finset.mem_univ _)).elim,
        if_pos (show e (q.symm k) = k from q.apply_symm_apply k)]
    have hκ : ∀ a μ, κ a μ ≠ 0 → ∃ x ∈ T a, (-C.weightWord w₀ fun i => (x i : ℤ)) = μ := by
      intro a μ hμ
      rcases eq_or_ne a j with rfl | ha
      · simpa [T] using hω μ (by simpa [hκdef] using hμ)
      · refine ⟨g a, by simp [T, ha], ?_⟩
        rw [hg a ha]
        by_contra hne
        exact hμ (by simp [hκdef, ha, Pi.single_eq_of_ne' hne])
    have hκΓ : ∀ a, ∀ x ∈ T a, κ a (-C.weightWord w₀ fun i => (x i : ℤ)) ∈ laurentRing ℂ ∧
        RatFunc.eval (RingHom.id ℂ) (ζ : ℂ) (κ a (-C.weightWord w₀ fun i => (x i : ℤ))) =
          Γ a x := by
      intro a x hx
      rcases eq_or_ne a j with rfl | ha
      · simpa [hκdef, hΓdef] using hωΩ x (by simpa [T] using hx)
      · obtain rfl : x = g a := by simpa [T, ha] using hx
        simp only [hκdef, hΓdef, if_neg ha, update_of_ne ha, hg a ha, Pi.single_eq_same,
          Finsupp.single_eq_same]
        exact ⟨one_mem _, RatFunc.eval_one _ _⟩
    have hT : ∀ a, (Γ a).support ⊆ T a := fun a => by
      rcases eq_or_ne a j with rfl | ha
      · simpa [T, hΓdef] using hS
      · simp [T, hΓdef, ha]
    have hTr : ∀ a, ∀ x ∈ T a, (-C.weightWord w₀ fun i => (x i : ℤ)) ∈ Set.range col := by
      intro a x hx
      rcases eq_or_ne a j with rfl | ha
      · exact hSr x (by simpa [T] using hx)
      · obtain rfl : x = g a := by simpa [T, ha] using hx
        rw [hg a ha]
        exact hμs a ha
    have h' := (isColourValue_eval_braidValue hρ hw₀ hd w ζ (Γ ∘ q.symm) (T ∘ q.symm)
      (fun k => hT _) (fun k => hTr _) (fun k μ => κ (q.symm k) μ) (fun k => hκ _)
      fun k => hκΓ _).rename hD q.symm
    have hcomp : q.symm ∘ ReshetikhinTuraev.Component.mk w = g' :=
      funext fun p => (Equiv.symm_apply_eq _).2 (heg p).symm
    rw [hcomp, Equiv.symm_symm, Function.comp_assoc] at h'
    simp only [Equiv.symm_comp_self, Function.comp_id] at h'
    simp only [colouredValue, hsum]
    exact h'

/-- A handle slide over a component of one of two matching colours, each other component carrying
one module, is a banding of framed links of space with the values of these colours. -/
theorem exists_isLinkColourValue_slide (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hd : ∃ i, C.d i = 1) (h : ColourMatches C ζ col w₀ Ω Ω')
    (hcl : Braid.IsFramedClosure w L e) {n' m' : ℕ} {w' : List (Fin (n' - 1) × Bool)}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {e' : Fin m' → ReshetikhinTuraev.Component w'} (hcl' : Braid.IsFramedClosure w' L' e')
    {f : Fin m ≃ Fin m'} {i j : Fin m} (hat : Kirby.IsHandleSlideAt f i j L L')
    (hco : Kirby.Codirected (L'.toLink.component (f i)) (L.toLink.component i))
    (μs : Fin m → I → ℤ) (g : Fin m → I → ℕ)
    (hg : ∀ c, c ≠ j → (-C.weightWord w₀ fun i => (g c i : ℤ)) = μs c)
    (hμs : ∀ c, c ≠ j → μs c ∈ Set.range col) :
    ∃ (A B : Canon.SpatialFramedLink) (a : Fin m ≃ Fin A.numComponents)
      (q : Fin A.numComponents ≃ Fin B.numComponents),
      A.IsOrientedBandSlide B q (a i) (a j) ∧
        C.toOther.IsLinkColourValue ζ A
          (update (fun c => Finsupp.single (g c) (1 : ℂ)) j Ω' ∘ a.symm)
          (colouredValue C (ζ : ℂ) ρ col w₀ w e fun c =>
            if c = j then Ω else Pi.single (μs c) 1) ∧
        C.toOther.IsLinkColourValue ζ B
          ((update (fun c => Finsupp.single (g c) (1 : ℂ)) j Ω' ∘ a.symm) ∘ q.symm)
          (colouredValue C (ζ : ℂ) ρ col w₀ w' e' fun b =>
            if f.symm b = j then Ω else Pi.single (μs (f.symm b)) 1) := by
  classical
  let Γ : Fin m → Canon.CartanDatum.Colour I ℂ :=
    update (fun c => Finsupp.single (g c) 1) j Ω'
  obtain ⟨δ, A, B, a₁, b₁, hδ, hA, hAf, hB, hBf, hAB⟩ := hat.exists_isOrientedBandSlide
  have hid : L.toLink.reorient (update (fun _ => false) i δ) = L.toLink := by
    rw [hδ hco, update_eq_self]
    exact Knot.Link.ext fun k t => rfl
  rw [hid] at hA
  obtain ⟨F', a', hF, hFf, hX⟩ :=
    exists_isLinkColourValue_update hρ hw₀ hd h hcl j μs g hg hμs
  have hf : ∀ c, c ≠ f j → f.symm c ≠ j := fun c hc h => hc (f.symm_apply_eq.1 h)
  obtain ⟨G', b', hG, hGf, hY⟩ := exists_isLinkColourValue_update hρ hw₀ hd h hcl' (f j)
    (μs ∘ f.symm) (g ∘ f.symm) (fun c hc => hg _ (hf c hc)) fun c hc => hμs _ (hf c hc)
  have hX' := hX.of_isIsotopicVia (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink
    (hF.symm.trans hA) fun c => (hFf c).symm.trans (hAf c))
  have hY' := hY.of_isIsotopicVia (Knot.IntFramedLink.isIsotopicVia_of_isotopicB_toLink
    (hG.symm.trans hB) fun c => (hGf c).symm.trans (hBf c))
  have ha : (Γ ∘ a'.symm) ∘ (a'.symm.trans a₁).symm = Γ ∘ a₁.symm := by
    funext c; simp
  have hb : ((update (fun c => Finsupp.single (g (f.symm c)) 1) (f j) Ω') ∘ b'.symm) ∘
        (b'.symm.trans b₁).symm =
      (Γ ∘ a₁.symm) ∘ ((a₁.symm.trans f).trans b₁).symm := by
    funext c
    rcases eq_or_ne (b₁.symm c) (f j) with h | h
    · simp [Γ, h]
    · simp [Γ, h, hf _ h]
  rw [ha] at hX'
  erw [hb] at hY'
  refine ⟨A, B, a₁, _, hAB, hX', ?_⟩
  simpa [Function.comp_apply, Equiv.symm_apply_eq] using hY'

omit n w m L e in
/-- The values of the unknots framed `±1` in matching colours are not zero, for a Kirby colour. -/
theorem value_kink_ne_zero (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hd : ∃ i, C.d i = 1) (h : ColourMatches C ζ col w₀ Ω Ω')
    (hK : C.toOther.IsKirbyColour ζ Ω') (ε : ℤˣ) :
    IsStrongKirbyColor.value C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) Ω
      ([(0, decide (ε = 1))] : List (Fin (2 - 1) × Bool)) ≠ 0 := by
  obtain ⟨x, hx0, hx⟩ := hK.2 ε
  obtain ⟨-, v, hv, hxe⟩ := isColourValue_value_kink hρ hw₀ hd h ε
  obtain ⟨-, v', hv', hxe'⟩ := hx
  rwa [hxe, Finset.sum_congr rfl fun g hg => congrArg _ ((hv g hg).unique hK.1.1.1 (hv' g hg)),
    ← hxe']

/-- **A strong Kirby colour of the older part of the library is one here.** The colour of this library has to
be a colour, and to match the older one in every module that contains its weights. -/
theorem isStrongKirbyColor_of_isStrongKirbyColour (hC : C.IsSimple)
    (hΩ : C.toOther.IsStrongKirbyColour ζ Ω')
    (hcolour : (Function.support Ω).Finite ∧ (∀ μ ∈ Function.support Ω, ∀ i, 0 ≤ μ i) ∧
      ∀ μ, Ω μ ∈ IsStrongKirbyColor.coeffRing C)
    (hmatch : ∀ (N : ℕ)
      (ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
        Matrix (Fin N) (Fin N) (RatFunc ℂ)) (col : Fin N → I → ℤ) (w₀ : List I),
      IsLinkValue.IsHighestWeightSum C ratParam ρ col → C.IsLongestWord w₀ →
        Function.support Ω ⊆ Set.range col → ColourMatches C ζ col w₀ Ω Ω') :
    IsStrongKirbyColor C (ζ : ℂ) Ω := by
  classical
  obtain ⟨⟨hhs, hstrong⟩, hK⟩ := hΩ
  refine ⟨hC, Units.isOfFinOrder_val.2 hhs.1.2, hcolour, fun N ρ col w₀ hρ hw₀ hsupp => ?_⟩
  have hd := hC.2.2
  have hm := hmatch N ρ col w₀ hρ hw₀ hsupp
  have hD := hhs.1.1
  refine ⟨by simpa using value_kink_ne_zero hρ hw₀ hd hm hK 1,
    by simpa using value_kink_ne_zero hρ hw₀ hd hm hK (-1),
    fun n n' m m' w w' L L' e e' hcl hcl' => ?_⟩
  obtain ⟨F, a, hLF, hx⟩ := exists_isLinkColourValue_value hρ hw₀ hd hm hcl
  obtain ⟨G, b, hLG, hy⟩ := exists_isLinkColourValue_value hρ hw₀ hd hm hcl'
  refine ⟨fun hiso => ?_, fun hsl => ?_, fun f i j β hat hco hβ => ?_⟩
  · obtain ⟨r, hr⟩ := (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a b).2
      ((hLF.symm.trans hiso).trans hLG)
    obtain ⟨z, hz⟩ := Canon.CartanDatum.exists_isLinkColourValue hD ζ (F.reverseComponents r)
      fun _ => Ω'
    rw [hhs.2.1 F r _ z hx hz]
    exact (hz.of_isIsotopic hr).unique hy
  · obtain ⟨f, i, j, hat⟩ := hsl
    obtain ⟨δ, A, B, a₁, b₁, -, hA, hAf, hB, hBf, ε, φ, hAB, -⟩ := hat.exists_isOrientedBandSlide
    have hLA : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne A a₁).toSphere :=
      ⟨Equiv.refl _, update (fun _ => false) i δ, hA, fun k => (hAf k).symm⟩
    have hLB : L'.IsotopicB (Knot.IntFramedLink.ofPeriodOne B b₁).toSphere :=
      Knot.IntFramedLink.isotopicB_of_toLink hB fun k => (hBf k).symm
    exact hhs.2.2 F G _ _
      ⟨A, B, (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere a a₁).2
          (hLF.symm.trans hLA), ⟨_, _, _, ε, φ, hAB⟩,
        (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere b₁ b).2
          (hLB.symm.trans hLG)⟩ hx hy
  · choose! g hg hgr using fun c (hc : c ≠ j) =>
      exists_weight_eq_of_mem_range hρ hw₀ (β c) (hβ c hc)
    obtain ⟨A, B, a₁, q, hAB, hX, hY⟩ := exists_isLinkColourValue_slide hρ hw₀ hd hm hcl hcl' hat
      hco (fun c => C.toWeight (β c)) g hg hβ
    refine hstrong A B q (a₁ i) (a₁ j) _ _ _ hAB (by simp) (fun c hc => ?_) hX hY
    have hc' : a₁.symm c ≠ j := fun hh => hc (by rw [← hh, a₁.apply_symm_apply])
    simp only [Function.comp_apply, update_of_ne hc']
    exact hgr _ hc'

/-- **The surgery quotient.** The quotient of the value of a word by those of the unknots framed
`±1` is the normalised value of a framed link of every bundled copy of the manifold that the word
presents, and the link has the components and inertia indices of the word. -/
theorem exists_isKirbyColourValue_quotient (hρ : IsLinkValue.IsHighestWeightSum C ratParam ρ col)
    (hw₀ : C.IsLongestWord w₀) (hd : ∃ i, C.d i = 1) (h : ColourMatches C ζ col w₀ Ω Ω')
    (hK : C.toOther.IsKirbyColour ζ Ω')
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    (hs : Braid.IsClosureSurgery w M o) {T : Canon.ClosedOrientedManifold 3}
    (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation)) :
    ∃ F : Canon.SpatialFramedLink, T.IsPresentedBy F ∧
      F.numComponents = Fintype.card (ReshetikhinTuraev.Component w) ∧
      F.sigmaPos = ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia ∧
      F.sigmaNeg = ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia ∧
      F.IsKirbyColourValue C.toOther ζ Ω'
        (IsStrongKirbyColor.value C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) Ω w /
          (IsStrongKirbyColor.value C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) Ω
              ([(0, true)] : List (Fin (2 - 1) × Bool)) ^
              ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia *
            IsStrongKirbyColor.value C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) Ω
              ([(0, false)] : List (Fin (2 - 1) × Bool)) ^
              ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia)) := by
  obtain ⟨c, L', e', hcl, hsur⟩ := hs
  obtain ⟨F, a, hLF, hy⟩ := exists_isLinkColourValue_value hρ hw₀ hd h hcl
  have hp : ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia =
      F.sigmaPos := by
    rw [hcl.posInertia_linkingMatrix, ← hLF.posInertia_linkingMatrix_eq,
      Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne]
  have hn : ((ReshetikhinTuraev.linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia =
      F.sigmaNeg := by
    rw [hcl.negInertia_linkingMatrix, ← hLF.negInertia_linkingMatrix_eq,
      Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne]
  refine ⟨F, hsur.isPresentedBy_other hT hLF rfl fun i => rfl, ?_, hp.symm, hn.symm, _,
    fun ε => IsStrongKirbyColor.value C (ζ : ℂ) ρ col (braiding C ratParam ρ ρ w₀) Ω
      ([(0, decide (ε = 1))] : List (Fin (2 - 1) × Bool)), hy,
    fun ε => ⟨value_kink_ne_zero hρ hw₀ hd h hK ε, isColourValue_value_kink hρ hw₀ hd h ε⟩, ?_⟩
  · rw [← Fintype.card_congr (Equiv.ofBijective e' hcl.bijective), Fintype.card_fin]
    exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr a.symm).trans (Fintype.card_fin _))
  · rw [hp, hn]
    simp

end Export

end
