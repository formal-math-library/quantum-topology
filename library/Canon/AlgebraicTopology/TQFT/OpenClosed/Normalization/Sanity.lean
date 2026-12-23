import Canon.AlgebraicTopology.TQFT.OpenClosed.Normalization
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Sanity
import Canon.Lemmas.OpenClosedTFT.DisjointAnnuli
import Canon.Lemmas.OpenClosedTFT.RankOneProducts
import Canon.Lemmas.OpenClosedTFT.ScalarTheory
import Canon.Lemmas.Topology.Separating

/-!
Tests for the normalization axiom of open-closed topological field theories: the products of
every theory obey it, the identity cylinder and the identity half-strip exist, and a family of
products which rescales the scalar theory obeys the axiom exactly when no weight is put on the
bulk sector nor on any boundary sector.  The axiom asks nothing of other surfaces: products
which are twice those of the scalar theory away from the cylinders and the discs obey it, and
so do products which are not the identity on an annulus with two open string boundaries.
Products which give a projector to the cylinder do not obey it; the identities of the tensor
powers of a plane do.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory.NormalizationSanity

open Set TensorProduct OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory
open scoped Manifold ContDiff

variable {L : Type}

/-- **Every theory obeys the normalization axiom.**  The products of an open-closed topological
field theory give the identity to the identity cylinder and to every identity half-strip. -/
theorem isNormalized_Φ (T : OpenClosedTopologicalFieldTheory.{0} L) :
    IsNormalized T.H fun {_ _ _ _} S {_ _} h => T.Φ S h :=
  ⟨fun _ _ _ h hS => Sanity.Φ_cylinder T h hS, fun a b _ _ _ h hS => Sanity.Φ_halfStrip T a b h hS⟩

/-- **The two elementary surfaces exist, and the axiom speaks about them.**  For normalized
products there are an identity cylinder and, for all labels `a` and `b`, an identity half-strip
whose open string boundaries run from a curve labelled `a` to one labelled `b`; on each the
incoming string boundary is not the outgoing one, and the product is the identity map. -/
theorem IsNormalized.exists_surfaces {H : Option (L × L) → Type} [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)]
    {Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
      (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
      IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))}
    (hΦ : IsNormalized H @Φ) :
    (∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
      Nonempty (S.W ≃ₜ Circle × unitInterval) ∧ inc 0 ≠ out 0 ∧ Φ S h = LinearMap.id) ∧
    ∀ a b : L, ∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => some (a, b)) (fun _ => some (a, b)) inc out),
      Nonempty (S.W ≃ₜ unitInterval × unitInterval) ∧ inc 0 ≠ out 0 ∧
        Φ S h = LinearMap.id := by
  constructor
  · obtain ⟨S, inc, out, C₀, C₁, hS, h0, h1, h⟩ := Sanity.exists_isEnumeration_cylinder L
    refine ⟨S, inc, out, h, hS, fun he => ?_, hΦ.1 S inc out h hS⟩
    rw [he, h1] at h0
    exact Bool.noConfusion (Sum.inl.inj (Prod.ext_iff.1 h0).2)
  · intro a b
    obtain ⟨S, inc, out, h, hS, hne, -⟩ := Sanity.exists_isEnumeration_halfStrip b a
    exact ⟨S, inc, out, h, hS, hne, hΦ.2 a b S inc out h hS⟩

/-- A multiple of the product of the scalar theory with one input and one output is the
identity only when the factor is `1`. -/
theorem smul_scalarProduct_eq_id_iff (c : ℂ) : c • scalarProduct 1 1 = LinearMap.id ↔ c = 1 := by
  constructor
  · intro he
    rw [scalarProduct_self] at he
    have h1 := LinearMap.congr_fun he (⨂ₜ[ℂ] _ : Fin 1, (1 : ℂ))
    have h2 := congrArg (PiTensorProduct.subsingletonEquiv (R := ℂ) (s := fun _ : Fin 1 => ℂ)
      (0 : Fin 1)) h1
    simpa using h2
  · rintro rfl
    rw [one_smul, scalarProduct_self]

/-- **Rescaled products.**  Give every incoming string boundary of the sector `s` the weight
`w s`, and multiply each product of the scalar theory by the weights of its incoming string
boundaries.  These products obey the normalization axiom exactly when every weight is `1`: the
weight of the bulk sector is seen by the cylinder, the weight of the sector of two labels by
the half-strip of these labels. -/
theorem isNormalized_weighted_iff (w : Option (L × L) → ℂ) :
    IsNormalized (scalarTheory L).H
        (fun {_ _ a _} S {_ _} h => (∏ i, w (a i)) • (scalarTheory L).Φ S h) ↔
      ∀ s, w s = 1 := by
  have key : ∀ (s : Option (L × L)) (S : OpenClosedBorderedSurface.{0} L)
      (inc out : Fin 1 → Fin S.n) (h : IsEnumeration S (fun _ => s) (fun _ => s) inc out),
      (∏ _i : Fin 1, w s) • (scalarTheory L).Φ S h = LinearMap.id → w s = 1 := by
    intro s S inc out h he
    have he' : (∏ _i : Fin 1, w s) • scalarProduct 1 1 = LinearMap.id := he
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] at he'
    exact (smul_scalarProduct_eq_id_iff _).1 he'
  constructor
  · rintro ⟨h1, h2⟩ s
    rcases s with _ | ⟨a, b⟩
    · obtain ⟨S, inc, out, -, -, hS, -, -, h⟩ := Sanity.exists_isEnumeration_cylinder L
      exact key none S inc out h (h1 S inc out h hS)
    · obtain ⟨S, inc, out, h, hS, -, -⟩ := Sanity.exists_isEnumeration_halfStrip b a
      exact key (some (a, b)) S inc out h (h2 a b S inc out h hS)
  · intro hw
    have key' : ∀ (s : Option (L × L)) (S : OpenClosedBorderedSurface.{0} L)
        (inc out : Fin 1 → Fin S.n) (h : IsEnumeration S (fun _ => s) (fun _ => s) inc out),
        (∏ _i : Fin 1, w s) • (scalarTheory L).Φ S h = LinearMap.id := by
      intro s S inc out h
      have he : (∏ _i : Fin 1, w s) • scalarProduct 1 1 = LinearMap.id := by
        rw [hw s, Finset.prod_const_one, one_smul, scalarProduct_self]
      exact he
    exact ⟨fun S inc out h _ => key' none S inc out h,
      fun a b S inc out h _ => key' (some (a, b)) S inc out h⟩

/-- **The cylinder alone decides.**  Products which give the weight `2` to each incoming closed
string boundary and no weight to the open ones are not normalized, although every half-strip
gives the identity. -/
theorem not_isNormalized_bulk_weight :
    ¬ IsNormalized (scalarTheory L).H
      (fun {_ _ a _} S {_ _} h =>
        (∏ i, if a i = none then (2 : ℂ) else 1) • (scalarTheory L).Φ S h) := by
  intro h
  have h1 := (isNormalized_weighted_iff fun s => if s = none then (2 : ℂ) else 1).1 h none
  norm_num at h1

/-- **The half-strip alone decides.**  Products which give the weight `2` to each incoming
open string boundary and no weight to the closed ones are not normalized, although every
cylinder gives the identity. -/
theorem not_isNormalized_boundary_weight (c d : L) :
    ¬ IsNormalized (scalarTheory L).H
      (fun {_ _ a _} S {_ _} h =>
        (∏ i, if a i = none then (1 : ℂ) else 2) • (scalarTheory L).Φ S h) := by
  intro h
  have h1 := (isNormalized_weighted_iff fun s => if s = none then (1 : ℂ) else 2).1 h
    (some (c, d))
  simp at h1

/-- **Example.**  The products of the scalar theory obey the normalization axiom. -/
theorem isNormalized_scalarTheory :
    IsNormalized (scalarTheory L).H fun {_ _ _ _} S {_ _} h => (scalarTheory L).Φ S h :=
  isNormalized_Φ (scalarTheory L)

/-- **Not normalized.**  Twice the products of the scalar theory do not obey the axiom: the
cylinder would give twice the identity. -/
theorem not_isNormalized_two_smul :
    ¬ IsNormalized (scalarTheory L).H
      (fun {_ _ _ _} S {_ _} h => (2 : ℂ) • (scalarTheory L).Φ S h) := by
  intro h
  obtain ⟨S, inc, out, -, -, hS, -, -, hE⟩ := Sanity.exists_isEnumeration_cylinder L
  have he : (2 : ℂ) • scalarProduct 1 1 = LinearMap.id := h.1 S inc out hE hS
  have h2 := (smul_scalarProduct_eq_id_iff _).1 he
  norm_num at h2

open scoped Classical in
/-- **Other surfaces are free.**  The axiom speaks about the cylinder and the half-strips only.
Multiply the products of the scalar theory by `2` on every surface which is neither a cylinder
`circle × [0, 1]` nor a disc `[0, 1] × [0, 1]`.  These products are normalized, and they do not
give the identity to a surface with one incoming and one outgoing closed string boundary which
is not a cylinder: a cylinder next to an annulus whose two boundary circles bear a label. -/
theorem isNormalized_and_exists_ne_id [Nonempty L] :
    IsNormalized (scalarTheory L).H
        (fun {_ _ _ _} S {_ _} h =>
          (if Nonempty (S.W ≃ₜ Circle × unitInterval) ∨
              Nonempty (S.W ≃ₜ unitInterval × unitInterval) then (1 : ℂ) else 2) •
            (scalarTheory L).Φ S h) ∧
      ∃ (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n)
        (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
        ¬ Nonempty (S.W ≃ₜ Circle × unitInterval) ∧
          (if Nonempty (S.W ≃ₜ Circle × unitInterval) ∨
              Nonempty (S.W ≃ₜ unitInterval × unitInterval) then (1 : ℂ) else 2) •
            (scalarTheory L).Φ S h ≠ LinearMap.id := by
  refine ⟨⟨fun S inc out h hS => ?_, fun a b S inc out h hS => ?_⟩, ?_⟩
  · beta_reduce
    rw [if_pos (Or.inl hS), one_smul]
    exact scalarProduct_self 1
  · beta_reduce
    rw [if_pos (Or.inr hS), one_smul]
    exact scalarProduct_self 1
  · obtain ⟨c⟩ := ‹Nonempty L›
    have hE : IsEnumeration
        (OpenClosedAnnulus.twoAnnuli (L := L) ![true, false, true, false]
          ![none, none, some c, some c])
        (fun _ : Fin 1 => none) (fun _ : Fin 1 => none) (![0] : Fin 1 → Fin 4)
        (![1] : Fin 1 → Fin 4) := by
      refine OpenClosedAnnulus.isEnumeration_twoAnnuli _ _ _ _
        (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
        ?_ ?_ ?_ ?_
      · intro i
        fin_cases i
        exact ⟨rfl, rfl⟩
      · intro j
        fin_cases j
        exact ⟨rfl, rfl⟩
      · intro k hk hε
        fin_cases k
        · exact ⟨0, rfl⟩
        · exact absurd hε (by simp)
        · exact absurd hk (by simp)
        · exact absurd hk (by simp)
      · intro k hk hε
        fin_cases k
        · exact absurd hε (by simp)
        · exact ⟨0, rfl⟩
        · exact absurd hk (by simp)
        · exact absurd hk (by simp)
    have h1 := OpenClosedAnnulus.not_nonempty_homeomorph_twoAnnuli (L := L)
      ![true, false, true, false] ![none, none, some c, some c] (Circle × unitInterval)
    have h2 := OpenClosedAnnulus.not_nonempty_homeomorph_twoAnnuli (L := L)
      ![true, false, true, false] ![none, none, some c, some c] (unitInterval × unitInterval)
    refine ⟨_, _, _, hE, h1, ?_⟩
    rw [if_neg (not_or.2 ⟨h1, h2⟩)]
    intro he
    have h3 := (smul_scalarProduct_eq_id_iff 2).1 he
    norm_num at h3

section OpenAnnulus

open OpenClosedAnnulus Surface.CutExamples

/-- The annulus is not homeomorphic to the square. -/
theorem not_nonempty_annulus_homeomorph_square :
    ¬ Nonempty (Annulus ≃ₜ unitInterval × unitInterval) := by
  rintro ⟨e⟩
  have : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  exact Circle.not_contractibleSpace_circle_prod unitInterval
    (annulusHomeomorph.symm.trans e).contractibleSpace

/-- An annulus with one incoming and one outgoing open string boundary on one of its boundary
circles, both from the curve labelled `a` to the curve labelled `b`; the other boundary circle
is a curve labelled `c`. -/
theorem isEnumeration_openStrings (a b c : L) (ε : Bool) :
    IsEnumeration (openStrings b a (some c) ε) (fun _ : Fin 1 => some (a, b))
      (fun _ : Fin 1 => some (a, b)) (![0] : Fin 1 → Fin 5) (![2] : Fin 1 → Fin 5) := by
  have h0 := isString_openStrings_zero b a (some c) ε
  have h2 := isString_openStrings_two b a (some c) ε
  refine ⟨Function.injective_of_subsingleton _, Function.injective_of_subsingleton _, ?_, ?_,
    ?_, ?_⟩
  · intro i
    fin_cases i
    exact h0
  · intro j
    fin_cases j
    exact h2
  · intro k s hk
    fin_cases k
    · exact ⟨0, rfl⟩
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact (Sanity.not_isString_true_and_false _ hk h2).elim
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
  · intro k s hk
    fin_cases k
    · exact (Sanity.not_isString_true_and_false _ h0 hk).elim
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact ⟨0, rfl⟩
    · exact absurd hk.1 (by simp [openStrings, stringLabel])
    · exact absurd hk.1 (by simp [openStrings, stringLabel])

open scoped Classical in
/-- **Among the surfaces with open strings only the disc is asked.**  There are products on the
line `ℂ` which obey the normalization axiom and do not give the identity to an annulus with one
incoming and one outgoing open string boundary, both from a boundary curve labelled `a` to one
labelled `b`: the identity is asked of the half-strip, a disc, and not of every surface with
one incoming and one outgoing open string boundary of the same sector. -/
theorem exists_isNormalized_open_ne_id (a b : L) :
    ∃ (Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
        (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
        IsEnumeration S a b inc out → ((⨂[ℂ] _ : Fin m, ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ))
      (S : OpenClosedBorderedSurface.{0} L) (inc out : Fin 1 → Fin S.n)
      (h : IsEnumeration S (fun _ => some (a, b)) (fun _ => some (a, b)) inc out),
      IsNormalized (fun _ : Option (L × L) => ℂ) @Φ ∧
        Nonempty (S.W ≃ₜ Circle × unitInterval) ∧
          ¬ Nonempty (S.W ≃ₜ unitInterval × unitInterval) ∧ Φ S h ≠ LinearMap.id := by
  refine ⟨fun {m n s _} S {_ _} _ =>
      (if (∃ i, (s i).isSome = true) ∧ ¬ Nonempty (S.W ≃ₜ unitInterval × unitInterval)
        then (2 : ℂ) else 1) • scalarProduct m n,
    openStrings b a (some a) true, (![0] : Fin 1 → Fin 5), (![2] : Fin 1 → Fin 5),
    isEnumeration_openStrings a b a true,
    ⟨fun S inc out h hS => ?_, fun a' b' S inc out h hS => ?_⟩,
    ⟨annulusHomeomorph⟩, not_nonempty_annulus_homeomorph_square, fun he => ?_⟩
  · beta_reduce
    rw [if_neg fun hc => by
      obtain ⟨⟨i, hi⟩, -⟩ := hc
      exact Bool.noConfusion hi, one_smul]
    exact scalarProduct_self 1
  · beta_reduce
    rw [if_neg fun hc => hc.2 hS, one_smul]
    exact scalarProduct_self 1
  · beta_reduce at he
    rw [if_pos ⟨⟨0, rfl⟩, not_nonempty_annulus_homeomorph_square⟩] at he
    have h3 := (smul_scalarProduct_eq_id_iff 2).1 he
    norm_num at h3

end OpenAnnulus

section Projector

/-- **A projector is not the identity.**  On the plane `ℂ × ℂ` let every surface send
`x₁ ⊗ ⋯ ⊗ x_m` to the product of the first coordinates of the `xᵢ` times
`(1, 0) ⊗ ⋯ ⊗ (1, 0)`.  With one input and one output this is the projector onto the first
axis, an idempotent map which is not zero; these products do not obey the normalization axiom,
which asks the cylinder and the half-strips to give the identity, not a projector. -/
theorem not_isNormalized_projector :
    rankOneProduct (fun _ : Fin 1 => LinearMap.fst ℂ ℂ ℂ) (fun _ : Fin 1 => (1, 0)) ∘ₗ
          rankOneProduct (fun _ : Fin 1 => LinearMap.fst ℂ ℂ ℂ) (fun _ : Fin 1 => (1, 0)) =
        rankOneProduct (fun _ : Fin 1 => LinearMap.fst ℂ ℂ ℂ) (fun _ : Fin 1 => (1, 0)) ∧
      rankOneProduct (fun _ : Fin 1 => LinearMap.fst ℂ ℂ ℂ) (fun _ : Fin 1 => (1, 0)) ≠ 0 ∧
      ¬ IsNormalized (fun _ : Option (L × L) => ℂ × ℂ)
        (fun {_ _ _ _} _ {_ _} _ =>
          rankOneProduct (fun _ => LinearMap.fst ℂ ℂ ℂ) fun _ => (1, 0)) := by
  refine ⟨?_, fun h0 => ?_, fun hN => ?_⟩
  · refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    change rankOneProduct _ _ (rankOneProduct _ _ (⨂ₜ[ℂ] i, x i)) =
      rankOneProduct _ _ (⨂ₜ[ℂ] i, x i)
    rw [rankOneProduct_tprod, map_smul, rankOneProduct_tprod]
    simp
  · have h1 := LinearMap.congr_fun h0 (⨂ₜ[ℂ] _ : Fin 1, ((1, 0) : ℂ × ℂ))
    rw [rankOneProduct_tprod] at h1
    have h2 := congrArg (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 1) ℂ).compLinearMap fun _ => LinearMap.fst ℂ ℂ ℂ)) h1
    simp at h2
  · obtain ⟨S, inc, out, -, -, hS, -, -, h⟩ := Sanity.exists_isEnumeration_cylinder L
    have he : rankOneProduct (fun _ : Fin 1 => LinearMap.fst ℂ ℂ ℂ)
        (fun _ : Fin 1 => ((1, 0) : ℂ × ℂ)) = LinearMap.id := hN.1 S inc out h hS
    have h1 := LinearMap.congr_fun he (⨂ₜ[ℂ] _ : Fin 1, ((0, 1) : ℂ × ℂ))
    rw [rankOneProduct_tprod] at h1
    have h2 := congrArg (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 1) ℂ).compLinearMap fun _ => LinearMap.snd ℂ ℂ ℂ)) h1
    simp at h2

/-- **A normalized family on the plane.**  On the plane `ℂ × ℂ` let a surface with as many
outgoing as incoming string boundaries give the identity of the tensor power, and every other
surface the zero map.  These products obey the normalization axiom. -/
theorem isNormalized_plane :
    IsNormalized (fun _ : Option (L × L) => ℂ × ℂ)
      (fun {m n _ _} _ {_ _} _ =>
        if h : m = n then
          (PiTensorProduct.reindex ℂ (fun _ : Fin m => ℂ × ℂ) (finCongr h)).toLinearMap
        else 0) := by
  have key : (PiTensorProduct.reindex ℂ (fun _ : Fin 1 => ℂ × ℂ)
      (finCongr (rfl : 1 = 1))).toLinearMap = LinearMap.id := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun x => ?_)
    simp
  refine ⟨fun S inc out h hS => ?_, fun a b S inc out h hS => ?_⟩
  · beta_reduce
    rw [dif_pos rfl]
    exact key
  · beta_reduce
    rw [dif_pos rfl]
    exact key

end Projector

end OpenClosedTopologicalFieldTheory.NormalizationSanity

end
