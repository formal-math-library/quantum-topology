/-
A chain map of minus complexes that is a graded isomorphism up to shifts gives an equivalence.
-/
import Canon.Lemmas.FloerAnalysis.ALG.MinusCriterion
import Canon.Lemmas.FloerAnalysis.ALG.TopClass
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.MINUS.Assembly
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic

/-!
# Transfer of the normalised gradings along a chain map

Let `f` be a chain map between the minus complexes of two doubly pointed diagrams that moves the
Maslov grading by `a` and the Alexander levels by at most `b`, and that is bijective on the
homology of the associated graded complexes at `U = 0`.  For the shifted gradings of the target
`f` is an equivalence, so it carries top classes to top classes and `a = 0`.  The ranks of the
associated graded homology are then moved by `b`; being symmetric about `0` on both sides and
zero almost everywhere but not everywhere, they force `b = 0`.  So the complexes are equivalent
for the normalised gradings: every move of diagrams only has to produce such a map.

## Main results

* `FloerAnalysis.MinusLaws.filteredHomotopyEquivalent_of_normalised`: no shift remains.
* `FloerAnalysis.MinusLaws.areMinusEquivalent_of_chainMap`: the equivalence of the complexes.
* `FloerAnalysis.MinusLaws.AreMinusEquivalent.symm`, `.trans`.
-/

open scoped Manifold ContDiff

open HeegaardFloer

noncomputable section

namespace FloerAnalysis.MinusLaws

section Bigraded

variable {G G' : Type*} {l : ℕ} {M : G → ℤ} {A : G → Fin l → ℚ} {M' : G' → ℤ}
  {A' : G' → Fin l → ℚ} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}

/-- A map commutes with restriction to two sets of generators that its entries match. -/
theorem map_filter_of_entries {F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {p : G → Prop}
    {q : G' → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x y, F (Finsupp.single x 1) y ≠ 0 → (p x ↔ q y)) (c : G →₀ ZMod 2) :
    F (c.filter p) = (F c).filter q := by
  induction c using Finsupp.induction_linear with
  | zero => rw [show (0 : G →₀ ZMod 2).filter p = 0 from Finsupp.ext fun _ => by
        simp [Finsupp.filter_apply], map_zero,
      show (0 : G' →₀ ZMod 2).filter q = 0 from Finsupp.ext fun _ => by simp [Finsupp.filter_apply]]
  | add u v hu hv => rw [Finsupp.filter_add, map_add, map_add, Finsupp.filter_add, hu, hv]
  | single x t =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.filter_smul, Finsupp.filter_smul, map_smul]
    congr 1
    refine Finsupp.ext fun y => ?_
    by_cases hy : F (Finsupp.single x 1) y = 0
    · rw [Finsupp.filter_apply, hy, ite_self]
      by_cases hx : p x
      · rw [Finsupp.filter_single_of_pos p hx, hy]
      · rw [Finsupp.filter_single_of_neg p hx, map_zero, Finsupp.zero_apply]
    · by_cases hx : p x
      · rw [Finsupp.filter_single_of_pos p hx, Finsupp.filter_apply, if_pos ((h x y hy).1 hx)]
      · rw [Finsupp.filter_single_of_neg p hx, map_zero, Finsupp.filter_apply,
          if_neg fun hq => hx ((h x y hy).2 hq), Finsupp.zero_apply]

open Classical in
/-- The part of a chain in one bidegree. -/
theorem filter_mem_bigradedPiece (c : G →₀ ZMod 2) (e : ℤ) (s : Fin l → ℚ) :
    c.filter (fun x => M x = e ∧ A x = s) ∈ bigradedPiece M A e s :=
  (Finsupp.mem_supported _ _).2 fun _ hx =>
    (Finset.mem_filter.1 (Finsupp.support_filter (fun x => M x = e ∧ A x = s) c ▸ hx)).2

open Classical in
/-- A chain of one bidegree is its part in that bidegree. -/
theorem filter_eq_of_mem_bigradedPiece {c : G →₀ ZMod 2} {e : ℤ} {s : Fin l → ℚ}
    (hc : c ∈ bigradedPiece M A e s) : c.filter (fun x => M x = e ∧ A x = s) = c :=
  (Finsupp.filter_eq_self_iff _ _).2 fun _ hx =>
    (Finsupp.mem_supported _ _).1 hc (Finsupp.mem_support_iff.2 hx)

/-- A bigraded differential carries the part in the bidegree above to the part below. -/
theorem map_filter_bidegree [DecidableEq (Fin l → ℚ)]
    (hd : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → M y = M x - 1 ∧ A y = A x)
    (c : G →₀ ZMod 2) (e : ℤ) (s : Fin l → ℚ) :
    d (c.filter fun x => M x = e + 1 ∧ A x = s) = (d c).filter fun x => M x = e ∧ A x = s :=
  map_filter_of_entries (fun x y h => by
    obtain ⟨h1, h2⟩ := hd x y h
    rw [h2]
    exact and_congr (by omega) Iff.rfl) c

/-- A chain map that moves both gradings by constants and is bijective on homology moves the
ranks of the bigraded homology by these constants. -/
theorem finrank_bigradedHomology_eq_of_bijective
    (hd : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → M y = M x - 1 ∧ A y = A x)
    (hd' : ∀ x y, d' (Finsupp.single x 1) y ≠ 0 → M' y = M' x - 1 ∧ A' y = A' x)
    {F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {a : ℤ} {b : Fin l → ℚ}
    (hF : ∀ x y, F (Finsupp.single x 1) y ≠ 0 → M' y = M x + a ∧ A' y = A x + b)
    (hcomm : F ∘ₗ d = d' ∘ₗ F) (hbij : Function.Bijective (homologyMap F hcomm))
    (e : ℤ) (s : Fin l → ℚ) :
    Module.finrank (ZMod 2) (bigradedHomology d M A e s) =
      Module.finrank (ZMod 2) (bigradedHomology d' M' A' (e + a) (s + b)) := by
  classical
  have hsh : ∀ e s (c : G →₀ ZMod 2), F (c.filter fun x => M x = e ∧ A x = s) =
      (F c).filter fun y => M' y = e + a ∧ A' y = s + b := fun e s c =>
    map_filter_of_entries (fun x y h => by
      obtain ⟨h1, h2⟩ := hF x y h
      rw [h1, h2, add_left_inj, add_left_inj]) c
  have hmap : ∀ e s, ∀ c ∈ bigradedPiece M A e s, F c ∈ bigradedPiece M' A' (e + a) (s + b) :=
    fun e s c hc => by
      rw [← filter_eq_of_mem_bigradedPiece hc, hsh]
      exact filter_mem_bigradedPiece _ _ _
  have hfd : ∀ c, F (d c) = d' (F c) := fun c => LinearMap.congr_fun hcomm c
  let Φ : ↥(bigradedPiece M A e s ⊓ LinearMap.ker d) →ₗ[ZMod 2]
      ↥(bigradedPiece M' A' (e + a) (s + b) ⊓ LinearMap.ker d') :=
    F.restrict fun c hc => ⟨hmap e s c hc.1, show d' (F c) = 0 by rw [← hfd, show d c = 0 from hc.2,
      map_zero]⟩
  let B : Submodule (ZMod 2) ↥(bigradedPiece M A e s ⊓ LinearMap.ker d) :=
    ((bigradedPiece M A (e + 1) s).map d).comap
      (bigradedPiece M A e s ⊓ LinearMap.ker d).subtype
  let B' : Submodule (ZMod 2) ↥(bigradedPiece M' A' (e + a) (s + b) ⊓ LinearMap.ker d') :=
    ((bigradedPiece M' A' (e + a + 1) (s + b)).map d').comap
      (bigradedPiece M' A' (e + a) (s + b) ⊓ LinearMap.ker d').subtype
  have hB : B ≤ B'.comap Φ := by
    intro c hc
    obtain ⟨u, hu, hdu⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1 hc)
    refine Submodule.mem_comap.2 (Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨F u, ?_, ?_⟩))
    · rw [show e + a + 1 = e + 1 + a by ring]
      exact hmap _ _ u hu
    · rw [← hfd, hdu]
      rfl
  show Module.finrank (ZMod 2) (↥(bigradedPiece M A e s ⊓ LinearMap.ker d) ⧸ B) =
    Module.finrank (ZMod 2) (↥(bigradedPiece M' A' (e + a) (s + b) ⊓ LinearMap.ker d') ⧸ B')
  let ψ := Submodule.mapQ B B' Φ hB
  have hψ : Function.Bijective ψ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun q hq => ?_, fun q => ?_⟩
    · obtain ⟨⟨c, hc, hdc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      obtain ⟨u, -, hu⟩ := hq
      obtain ⟨v, hv⟩ : c ∈ LinearMap.range d := by
        refine (homologyMk_eq_zero_iff (c := ⟨c, hdc⟩)).1 (hbij.1 ?_)
        rw [map_zero, homologyMap_homologyMk, homologyMk_eq_zero_iff]
        exact ⟨u, hu⟩
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨v.filter fun x => M x = e + 1 ∧ A x = s, filter_mem_bigradedPiece _ _ _, ?_⟩
      show d _ = c
      rw [map_filter_bidegree hd, hv]
      exact filter_eq_of_mem_bigradedPiece hc
    · obtain ⟨⟨w, hw, hdw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨q₀, hq₀⟩ := hbij.2 (homologyMk d' ⟨w, hdw⟩)
      obtain ⟨⟨c, hc⟩, rfl⟩ := homologyMk_surjective d q₀
      rw [homologyMap_homologyMk, homologyMk_eq_iff] at hq₀
      obtain ⟨u, hu⟩ := hq₀
      have hcyc : d (c.filter fun x => M x = e ∧ A x = s) = 0 := by
        have h := map_filter_bidegree hd c (e - 1) s
        rw [sub_add_cancel] at h
        rw [h, show d c = 0 from hc, Finsupp.filter_zero]
      refine ⟨Submodule.Quotient.mk ⟨_, filter_mem_bigradedPiece c e s, hcyc⟩, ?_⟩
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
      refine ⟨u.filter fun y => M' y = e + a + 1 ∧ A' y = s + b, filter_mem_bigradedPiece _ _ _, ?_⟩
      show d' _ = F (c.filter fun x => M x = e ∧ A x = s) - w
      rw [map_filter_bidegree hd', hsh]
      conv_rhs => rw [← filter_eq_of_mem_bigradedPiece hw, ← Finsupp.filter_sub]
      exact congrArg _ hu
  exact (LinearEquiv.ofBijective ψ hψ).finrank_eq

/-- The totals over the Maslov gradings are moved by the shift of the levels. -/
theorem finsum_finrank_eq_of_bijective
    (hd : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → M y = M x - 1 ∧ A y = A x)
    (hd' : ∀ x y, d' (Finsupp.single x 1) y ≠ 0 → M' y = M' x - 1 ∧ A' y = A' x)
    {F : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {a : ℤ} {b : Fin l → ℚ}
    (hF : ∀ x y, F (Finsupp.single x 1) y ≠ 0 → M' y = M x + a ∧ A' y = A x + b)
    (hcomm : F ∘ₗ d = d' ∘ₗ F) (hbij : Function.Bijective (homologyMap F hcomm))
    (s : Fin l → ℚ) :
    ∑ᶠ e, Module.finrank (ZMod 2) (bigradedHomology d M A e s) =
      ∑ᶠ e, Module.finrank (ZMod 2) (bigradedHomology d' M' A' e (s + b)) := by
  rw [← finsum_comp_equiv (Equiv.addRight a)
    (f := fun e => Module.finrank (ZMod 2) (bigradedHomology d' M' A' e (s + b)))]
  exact finsum_congr fun e =>
    finrank_bigradedHomology_eq_of_bijective hd hd' hF hcomm hbij e s

/-- A bidegree without generators has no homology. -/
theorem finrank_bigradedHomology_eq_zero {e : ℤ} {s : Fin l → ℚ}
    (h : ∀ x, ¬(M x = e ∧ A x = s)) :
    Module.finrank (ZMod 2) (bigradedHomology d M A e s) = 0 := by
  have : Subsingleton (bigradedHomology d M A e s) := by
    refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun v _ => ?_)
    rw [show v = 0 from Subtype.ext (Finsupp.ext fun x => ?_)]
    · exact zero_mem _
    · by_contra hx
      exact h x ((Finsupp.mem_supported _ _).1 v.2.1 (Finsupp.mem_support_iff.2 hx))
  exact Module.finrank_zero_of_subsingleton

/-- The levels of the bigraded homology are levels of generators. -/
theorem mem_range_of_finsum_finrank_ne_zero {s : Fin l → ℚ}
    (h : ∑ᶠ e, Module.finrank (ZMod 2) (bigradedHomology d M A e s) ≠ 0) : s ∈ Set.range A := by
  by_contra hs
  exact h (finsum_eq_zero_of_forall_eq_zero fun e =>
    finrank_bigradedHomology_eq_zero fun x hx => hs ⟨x, hx.2⟩)

/-- A bigraded differential without homology in any bidegree is exact. -/
theorem ker_le_range_of_finsum_finrank_eq_zero [Finite G]
    (hd : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → M y = M x - 1 ∧ A y = A x)
    (h : ∀ s, ∑ᶠ e, Module.finrank (ZMod 2) (bigradedHomology d M A e s) = 0) :
    LinearMap.ker d ≤ LinearMap.range d := by
  classical
  intro v hv
  have hsum : v = ∑ p ∈ v.support.image (fun x => (M x, A x)),
      v.filter fun x => M x = p.1 ∧ A x = p.2 := Finsupp.ext fun x => by
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.filter_apply]
    by_cases hx : v x = 0
    · simp [hx]
    · rw [Finset.sum_eq_single (M x, A x) (fun p _ hp => if_neg fun e => hp (Prod.ext e.1.symm
        e.2.symm)) (fun hm => absurd (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hx)) hm),
        if_pos ⟨rfl, rfl⟩]
  rw [hsum]
  refine Submodule.sum_mem _ fun p _ => ?_
  have hcyc : d (v.filter fun x => M x = p.1 ∧ A x = p.2) = 0 := by
    have := map_filter_bidegree hd v (p.1 - 1) p.2
    rw [sub_add_cancel] at this
    rw [this, show d v = 0 from hv, Finsupp.filter_zero]
  have hfin : ∀ e, Module.Finite (ZMod 2) (bigradedHomology d M A e p.2) := fun e =>
    Module.Finite.of_surjective (R := ZMod 2)
      (Submodule.mkQ _ : ↥(bigradedPiece M A e p.2 ⊓ LinearMap.ker d) →ₗ[ZMod 2]
        bigradedHomology d M A e p.2) (Submodule.mkQ_surjective _)
  have hsupp : (Function.support fun e =>
      Module.finrank (ZMod 2) (bigradedHomology d M A e p.2)).Finite := by
    refine (Set.finite_range M).subset fun e he => ?_
    by_contra hne
    exact he (finrank_bigradedHomology_eq_zero fun x hx => hne ⟨x, hx.1⟩)
  have h0 : Module.finrank (ZMod 2) (bigradedHomology d M A p.1 p.2) = 0 := by
    by_contra hne
    refine hne (Nat.eq_zero_of_le_zero (le_of_le_of_eq ?_ (h p.2)))
    exact single_le_finsum p.1 hsupp fun _ => Nat.zero_le _
  let B : Submodule (ZMod 2) ↥(bigradedPiece M A p.1 p.2 ⊓ LinearMap.ker d) :=
    ((bigradedPiece M A (p.1 + 1) p.2).map d).comap
      (bigradedPiece M A p.1 p.2 ⊓ LinearMap.ker d).subtype
  have : Subsingleton (↥(bigradedPiece M A p.1 p.2 ⊓ LinearMap.ker d) ⧸ B) := by
    have := hfin p.1
    exact Module.finrank_zero_iff.1 h0
  obtain ⟨u, -, hu⟩ := Submodule.mem_map.1 (Submodule.mem_comap.1
    ((Submodule.Quotient.mk_eq_zero B
      (x := ⟨_, filter_mem_bigradedPiece v p.1 p.2, hcyc⟩)).1 (this.elim _ _)))
  exact ⟨u, hu⟩

/-- A function with a period is zero everywhere or nowhere almost zero. -/
theorem eq_zero_of_periodic {T : (Fin l → ℚ) → ℕ} (hfin : (Function.support T).Finite)
    {s₀ c : Fin l → ℚ} (hs₀ : T s₀ ≠ 0) (hper : ∀ s, T (s + c) = T s) : c = 0 := by
  by_contra hc
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => s₀ + (k : ℚ) • c)
    (fun i j hij => ?_) (fun k => ?_) hfin
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hc
    have := congrFun (add_left_cancel hij) i₀
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact_mod_cast mul_right_cancel₀ hi₀ this
  · induction k with
    | zero => simpa using hs₀
    | succ k ih =>
      rw [Function.mem_support] at ih ⊢
      rwa [Nat.cast_succ, add_smul, one_smul, ← add_assoc, hper]

end Bigraded

section Normalised

variable {G G' : Type*} [Fintype G] [Fintype G']
  {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
  {δ' : (G' →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G' →₀ MvPolynomial (Fin 1) (ZMod 2))}
  {M : G → ℤ} {A : G → Fin 1 → ℚ} {M' : G' → ℤ} {A' : G' → Fin 1 → ℚ}

/-- **No shift remains.**  A chain map between normalised symmetric complexes that moves the
Maslov grading by `a`, the Alexander levels by at most `b`, and is bijective on the associated
graded homology at `U = 0`, has `a = 0`, `b = 0` and is an equivalence. -/
theorem filteredHomotopyEquivalent_of_normalised
    (hc : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id A) δ)
    (hc' : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M')
      (alexanderLevel id A') δ')
    (htop : ∃ c ∈ maslovPiece M 0, δ c = 0 ∧ c ∉ LinearMap.range δ)
    (hpos : ∀ e, 0 < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ)
    (hsym : ∀ s, ∑ᶠ e, Module.finrank (ZMod 2)
        (bigradedHomology (HS.sameLevel A A (constantPart δ)) M A e (-s)) =
      ∑ᶠ e, Module.finrank (ZMod 2)
        (bigradedHomology (HS.sameLevel A A (constantPart δ)) M A e s))
    (htop' : ∃ c ∈ maslovPiece M' 0, δ' c = 0 ∧ c ∉ LinearMap.range δ')
    (hpos' : ∀ e, 0 < e → ∀ c ∈ maslovPiece M' e, δ' c = 0 → c ∈ LinearMap.range δ')
    (hsym' : ∀ s, ∑ᶠ e, Module.finrank (ZMod 2)
        (bigradedHomology (HS.sameLevel A' A' (constantPart δ')) M' A' e (-s)) =
      ∑ᶠ e, Module.finrank (ZMod 2)
        (bigradedHomology (HS.sameLevel A' A' (constantPart δ')) M' A' e s))
    (f : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin 1) (ZMod 2)))
    (hf : f ∘ₗ δ = δ' ∘ₗ f) (a : ℤ) (b : ℚ)
    (hmon : ∀ x y, ∀ m ∈ (f (Finsupp.single x 1) y).support,
      M' y - 2 * (m 0 : ℤ) = M x + a ∧ A' y 0 - (m 0 : ℚ) ≤ A x 0 + b)
    (hbij : ∃ hc : HS.sameLevel A (fun y j => A' y j - b) (constantPart f) ∘ₗ
          HS.sameLevel A A (constantPart δ) =
        HS.sameLevel (fun y j => A' y j - b) (fun y j => A' y j - b) (constantPart δ') ∘ₗ
          HS.sameLevel A (fun y j => A' y j - b) (constantPart f),
      Function.Bijective
        (homologyMap (HS.sameLevel A (fun y j => A' y j - b) (constantPart f)) hc)) :
    a = 0 ∧ b = 0 ∧ FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ))
      (maslovPiece M) (alexanderLevel id A) δ (maslovPiece M') (alexanderLevel id A') δ' := by
  classical
  obtain ⟨hcomm, hbij⟩ := hbij
  set M'' : G' → ℤ := fun y => M' y - a with hM''
  set A'' : G' → Fin 1 → ℚ := fun y j => A' y j - b with hA''
  have hc'' : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M'')
      (alexanderLevel id A'') δ' := by
    refine isFilteredComplex M'' id A'' δ' (fun x y m hm => ?_) (fun x y m hm j => ?_) hc'.d_comp_d
    · have := mem_maslovPiece_iff.1 (hc'.d_mem_grade _ _ (single_mem_maslovPiece x)) y m hm
      simp only [hM'']
      omega
    · have := mem_alexanderLevel_iff.1 (hc'.d_mem_level _ _ (single_mem_alexanderLevel x)) y m hm j
      simp only [hA'']
      linarith
  have hfM : ∀ e, ∀ c ∈ maslovPiece M e, f c ∈ maslovPiece M'' e := fun e c hc => by
    rw [mem_maslovPiece_iff] at hc ⊢
    intro y m hm
    obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := exists_of_mem_support_map f hm
    have e1 := (hmon x y m₂ h₂).1
    have e2 := hc x m₁ h₁
    simp only [Finsupp.add_apply, Nat.cast_add, Fin.sum_univ_one, hM''] at e2 ⊢
    linarith
  have hfA : ∀ s, ∀ c ∈ alexanderLevel id A s, f c ∈ alexanderLevel id A'' s := fun s c hc => by
    rw [mem_alexanderLevel_iff] at hc ⊢
    intro y m hm j
    obtain ⟨x, m₁, h₁, m₂, h₂, rfl⟩ := exists_of_mem_support_map f hm
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have e1 := (hmon x y m₂ h₂).2
    have e2 := hc x m₁ h₁ 0
    simp only [id_eq, Finset.sum_filter, Fin.sum_univ_one, if_true, Finsupp.add_apply,
      Nat.cast_add, hA''] at e2 ⊢
    linarith
  have heq := FilteredHomotopyEquivalent.of_sameLevel_bijective hc hc'' f hfM hfA hf hbij
  obtain ⟨-, -, φ, ψ, H, H', hφ, hψ, -, -, -, -, -, -, hφd, hψd, hr, hr'⟩ := id heq
  obtain ⟨c, hcmem, hcδ, hcnot⟩ := htop
  obtain ⟨c', hc'mem, hc'δ, hc'not⟩ := htop'
  have ha : a = 0 := by
    have h1 : a ≤ 0 := not_lt.1 fun hlt => by
      have hmem : φ c ∈ maslovPiece M' a := by
        have := hφ 0 c hcmem
        rwa [hM'', maslovPiece_sub, zero_add] at this
      obtain ⟨v, hv⟩ := hpos' a hlt _ hmem
        ((LinearMap.congr_fun hφd c).symm.trans (by rw [LinearMap.comp_apply, hcδ, map_zero]))
      refine hcnot ⟨ψ v - H c, ?_⟩
      have e1 : δ (ψ v) = ψ (δ' v) := (LinearMap.congr_fun hψd v).symm
      have e2 : δ (H c) + H (δ c) = ψ (φ c) - c := LinearMap.congr_fun hr c
      rw [show δ c = 0 from hcδ, map_zero, add_zero] at e2
      show δ (ψ v - H c) = c
      rw [map_sub, e1, show δ' v = φ c from hv, e2, sub_sub_cancel]
    have h2 : 0 ≤ a := not_lt.1 fun hlt => by
      have hmem : ψ c' ∈ maslovPiece M (-a) := hψ (-a) c' (by
        rw [hM'', maslovPiece_sub, neg_add_cancel]
        exact hc'mem)
      obtain ⟨v, hv⟩ := hpos (-a) (by omega) _ hmem
        ((LinearMap.congr_fun hψd c').symm.trans (by rw [LinearMap.comp_apply, hc'δ, map_zero]))
      refine hc'not ⟨φ v - H' c', ?_⟩
      have e1 : δ' (φ v) = φ (δ v) := (LinearMap.congr_fun hφd v).symm
      have e2 : δ' (H' c') + H' (δ' c') = φ (ψ c') - c' := LinearMap.congr_fun hr' c'
      rw [show δ' c' = 0 from hc'δ, map_zero, add_zero] at e2
      show δ' (φ v - H' c') = c'
      rw [map_sub, e1, show δ v = ψ c' from hv, e2, sub_sub_cancel]
    omega
  have hS : HS.sameLevel A'' A'' (constantPart δ') = HS.sameLevel A' A' (constantPart δ') :=
    HS.projEntries_congr fun x y _ => by
      simp only [hA'', funext_iff, sub_left_inj]
  have hent : ∀ x y, HS.sameLevel A A (constantPart δ) (Finsupp.single x 1) y ≠ 0 →
      M y = M x - 1 ∧ A y = A x := fun x y hxy =>
    ⟨maslov_constantPart_eq_sub_one hc.d_mem_grade x y
      (Finsupp.mem_support_iff.2 (HS.of_projEntries_ne_zero hxy).2),
      (HS.of_projEntries_ne_zero hxy).1⟩
  have hent' : ∀ x y, HS.sameLevel A'' A'' (constantPart δ') (Finsupp.single x 1) y ≠ 0 →
      M' y = M' x - 1 ∧ A' y = A' x := fun x y hxy => by
    rw [hS] at hxy
    exact ⟨maslov_constantPart_eq_sub_one hc'.d_mem_grade x y
      (Finsupp.mem_support_iff.2 (HS.of_projEntries_ne_zero hxy).2),
      (HS.of_projEntries_ne_zero hxy).1⟩
  have hF : ∀ x y, HS.sameLevel A A'' (constantPart f) (Finsupp.single x 1) y ≠ 0 →
      M' y = M x + a ∧ A' y = A x + fun _ => b := fun x y hxy => by
    obtain ⟨e1, e2⟩ := HS.of_projEntries_ne_zero hxy
    refine ⟨?_, funext fun j => sub_eq_iff_eq_add.1 (congrFun e1 j)⟩
    have := maslov_eq_of_mem_support_constantPart (a := 0) (by simpa using hfM)
      (Finsupp.mem_support_iff.2 e2)
    simp only [hM''] at this
    omega
  obtain ⟨T, hT⟩ : ∃ T : (Fin 1 → ℚ) → ℕ, T = fun s => ∑ᶠ e, Module.finrank (ZMod 2)
      (bigradedHomology (HS.sameLevel A A (constantPart δ)) M A e s) := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T : (Fin 1 → ℚ) → ℕ, T = fun s => ∑ᶠ e, Module.finrank (ZMod 2)
      (bigradedHomology (HS.sameLevel A'' A'' (constantPart δ')) M' A' e s) := ⟨_, rfl⟩
  have hshift : ∀ s, T s = T' (s + fun _ => b) := fun s => by
    rw [hT, hT']
    exact finsum_finrank_eq_of_bijective hent hent' hF hcomm hbij s
  have hsymm : ∀ s, T (-s) = T s := fun s => hT ▸ hsym s
  have hsymm' : ∀ s, T' (-s) = T' s := fun s => by
    rw [hT', hS]
    exact hsym' s
  have hper : ∀ s, T (s + ((fun _ => b) + fun _ => b)) = T s := fun s => by
    rw [hshift s, ← hsymm', ← hsymm (s + _), hshift]
    congr 1
    abel
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, T s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨K, hK, -, -⟩ := MinusCriterion.exists_contraction (comp := id) δ hc.d_mem_grade
      hc.d_mem_level hc.d_comp_d
      (ker_le_range_of_finsum_finrank_eq_zero hent fun s => by simpa [hT] using hall s)
    refine hcnot ⟨K c, ?_⟩
    have e2 : δ (K c) + K (δ c) = c := LinearMap.congr_fun hK c
    rwa [show δ c = 0 from hcδ, map_zero, add_zero] at e2
  have hb : b = 0 := by
    have hfin : (Function.support T).Finite := (Set.finite_range A).subset fun s hs =>
      mem_range_of_finsum_finrank_ne_zero (d := HS.sameLevel A A (constantPart δ))
        (by rw [hT] at hs; exact hs)
    have h2 := congrFun (eq_zero_of_periodic hfin hs₀ hper) 0
    simpa using h2
  refine ⟨ha, hb, ?_⟩
  subst ha hb
  simpa [hM'', hA''] using heq

end Normalised

section Diagram

variable {D D' : SphereDiagram} {z : D.Surface} {z' : D'.Surface} {J : D.StructurePath}
  {J' : D'.StructurePath}

/-- The second basepoint of a diagram of a knot is off the circles. -/
theorem mem_offCurves_of_isDiagramOfKnot
    {K' : Knot.Link (𝓡 3) ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : IsDiagramOfKnot D z K') :
    z ∈ offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper) := by
  have hz := (h.isPointed.2.basepoint_mem 0).2
  simp only [Manifold3.circleSet, Set.mem_union, Set.mem_iUnion, Set.mem_range,
    Function.comp_apply, not_or, not_exists] at hz
  simp only [offCurves, curveUnion, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion,
    Set.mem_range, Function.comp_apply, not_or, not_exists]
  exact ⟨fun i t e => hz.1 i t (congrArg D.inclusion e),
    fun i t e => hz.2 i t (congrArg D.inclusion e)⟩

/-- The hat differential off both basepoints is the associated graded of the minus differential
at `U = 0`. -/
theorem hatFloerDifferential_eq_sameLevel
    (hz : z ∈ offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper))
    {M : D.Generator → ℤ} {A : D.Generator → Fin 1 → ℚ} (hg : IsKnotGrading D z J M A) :
    hatFloerDifferential SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => z) J =
      HS.sameLevel A A (constantPart (knotDifferential D J)) := by
  classical
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite ↥(torus.model SymmetricProductSpace.mk (Set.range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (Set.range ∘ D.upper)) := ‹Finite D.Generator›
  refine Counts.ext_entries fun x y => ?_
  refine (Grid.hatFloerDifferential_wz_apply hg.2.1 hz x y).trans
    (Eq.trans ?_ (HS.projEntries_apply _ _ x y).symm)
  have key : hatFloerDifferential SymmetricProductSpace.mk (Set.range ∘ D.lower)
      (Set.range ∘ D.upper) (fun _ : Fin 1 => D.basepoint) (fun _ : Fin 1 => D.basepoint) J
        (Finsupp.single x 1) y = constantPart (knotDifferential D J) (Finsupp.single x 1) y := by
    refine Eq.trans ?_ (DFunLike.congr_fun (constantPart_single (knotDifferential D J) x) y).symm
    change _ = MvPolynomial.constantCoeff (knotDifferential D J (Finsupp.single x 1) y)
    rw [MvPolynomial.constantCoeff_eq]
    exact (HatDifferential.single_apply (q := SymmetricProductSpace.mk)
      (w := fun _ : Fin 1 => D.basepoint) x y).trans
        (Grid.coeff_minusDifferential hg.1 x y 0).symm
  by_cases e : A x 0 = A y 0
  · rw [if_pos e, if_pos (funext fun j => by rw [Subsingleton.elim j 0, e])]
    exact key
  · rw [if_neg e, if_neg fun h => e (congrFun h 0).symm]

/-- The totals of the ranks of the associated graded homology at `U = 0` are symmetric. -/
theorem finsum_finrank_sameLevel_neg
    (hz : z ∈ offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper))
    {M : D.Generator → ℤ} {A : D.Generator → Fin 1 → ℚ} (hg : IsKnotGrading D z J M A)
    (s : Fin 1 → ℚ) :
    ∑ᶠ e, Module.finrank (ZMod 2)
        (bigradedHomology (HS.sameLevel A A (constantPart (knotDifferential D J))) M A e (-s)) =
      ∑ᶠ e, Module.finrank (ZMod 2)
        (bigradedHomology (HS.sameLevel A A (constantPart (knotDifferential D J))) M A e s) := by
  have h := hg.2.2.2.2 s
  rw [show alexanderReflection (id : Fin 1 → Fin 1) s = -s from funext fun j => by
    simp [alexanderReflection, Subsingleton.elim j 0, Finset.filter_true_of_mem]] at h
  rw [← hatFloerDifferential_eq_sameLevel hz hg]
  exact h.symm

/-- **Equivalence from a chain map.**  Two minus complexes are equivalent when for all their
gradings some chain map moves both gradings by constants and is bijective on the associated
graded homology at `U = 0`. -/
theorem areMinusEquivalent_of_chainMap (h : IsMinusComplex D z J) (h' : IsMinusComplex D' z' J')
    (hz : z ∈ offCurves (Set.range ∘ D.lower) (Set.range ∘ D.upper))
    (hz' : z' ∈ offCurves (Set.range ∘ D'.lower) (Set.range ∘ D'.upper))
    (hmap : ∀ M A M' A', IsKnotGrading D z J M A → IsKnotGrading D' z' J' M' A' →
      ∃ (f : (D.Generator →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
          (D'.Generator →₀ MvPolynomial (Fin 1) (ZMod 2))) (a : ℤ) (b : ℚ),
        f ∘ₗ knotDifferential D J = knotDifferential D' J' ∘ₗ f ∧
        (∀ x y, ∀ m ∈ (f (Finsupp.single x 1) y).support,
          M' y - 2 * (m 0 : ℤ) = M x + a ∧ A' y 0 - (m 0 : ℚ) ≤ A x 0 + b) ∧
        ∃ hc : HS.sameLevel A (fun y j => A' y j - b) (constantPart f) ∘ₗ
              HS.sameLevel A A (constantPart (knotDifferential D J)) =
            HS.sameLevel (fun y j => A' y j - b) (fun y j => A' y j - b)
                (constantPart (knotDifferential D' J')) ∘ₗ
              HS.sameLevel A (fun y j => A' y j - b) (constantPart f),
          Function.Bijective
            (homologyMap (HS.sameLevel A (fun y j => A' y j - b) (constantPart f)) hc)) :
    AreMinusEquivalent D z J D' z' J' := fun M A M' A' hg hg' => by
  obtain ⟨f, a, b, hf, hmon, hbij⟩ := hmap M A M' A' hg hg'
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite D'.Generator := AnalyticBridge.finite_generator D'
  have := Fintype.ofFinite D.Generator
  have := Fintype.ofFinite D'.Generator
  exact (filteredHomotopyEquivalent_of_normalised (h.2.2.2 M A hg) (h'.2.2.2 M' A' hg') hg.2.2.1
    hg.2.2.2.1 (finsum_finrank_sameLevel_neg hz hg) hg'.2.2.1 hg'.2.2.2.1
    (finsum_finrank_sameLevel_neg hz' hg') f hf a b hmon hbij).2.2

/-- The relation between minus complexes is symmetric. -/
theorem AreMinusEquivalent.symm (he : AreMinusEquivalent D z J D' z' J') :
    AreMinusEquivalent D' z' J' D z J :=
  fun _ _ _ _ hg hg' => (he _ _ _ _ hg' hg).symm

/-- The relation between minus complexes is transitive through a minus complex. -/
theorem AreMinusEquivalent.trans {D'' : SphereDiagram} {z'' : D''.Surface}
    {J'' : D''.StructurePath} (h' : IsMinusComplex D' z' J')
    (he : AreMinusEquivalent D z J D' z' J') (he' : AreMinusEquivalent D' z' J' D'' z'' J'') :
    AreMinusEquivalent D z J D'' z'' J'' := fun _ _ _ _ hg hg'' => by
  obtain ⟨M, A, hg'⟩ := h'.2.2.1
  exact (he _ _ _ _ hg hg').trans (he' _ _ _ _ hg' hg'')

end Diagram

end FloerAnalysis.MinusLaws
