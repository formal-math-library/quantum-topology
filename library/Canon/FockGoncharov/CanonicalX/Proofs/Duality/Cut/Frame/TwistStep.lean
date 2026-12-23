import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Face
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.StableChart.TwistFace

/-!
# One twist on the successive faces

Periods of one member of a list of compatible points move the face of the list on the support of
a good function by the linear map of the periods.

## Main statements

* `exists_twist_face`: the face of the list after repeated periods of one member.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph StableChart AtomicX

variable {E : Type*} [DecidableEq E] [Fintype E] {Γ : TrivalentRibbonGraph E}

/-- **One twist on the successive faces**: repeated periods of a member of a list of compatible
points fix the compatible points, and on the face of the list an exponent moves along the leg
vector by a multiple, at least `B`, of the value of the member on it. -/
theorem exists_twist_face {f : FractionRing (MvPolynomial E ℤ)}
    (hf : f ∈ goodLaurent (aAtlas Γ)) {w : List E} {P : LPoly E}
    (hP : evalLP (aAtlas Γ w) P = f) {A : List (E → ℤ)} {a : E → ℤ} (haA : a ∈ A)
    (hg : ∀ b ∈ A, Compatible (flips Γ w) a b) {l : E × Bool} {M : ℤ}
    (h : OneLeg (flips Γ w) a l M) (ha : HasNonnegCorners (flips Γ w) a)
    (hrig : ∀ x : E → ℤ, (∀ e, a e = 0 → x e = 0) → shear (flips Γ w) x = 0 → x = 0) (B : ℕ) :
    ∃ (u : List E) (e : ℤ), (B : ℤ) ≤ e ∧ flips (flips Γ w) u = flips Γ w ∧
      (∀ b, Compatible (flips Γ w) a b → tropAChart (flips Γ w) b u = b) ∧
      ∀ Q : LPoly E, evalLP (aAtlas Γ (w ++ u)) Q = f → ∀ n,
        n ∈ face Q.coeff.support A ↔
          n - (e * pairing a n) • legVector (flips Γ w) l ∈ face P.coeff.support A := by
  classical
  obtain ⟨i₀, hi₀⟩ := List.get_of_mem haA
  subst hi₀
  have hg' : ∀ i, Compatible (flips Γ w) (A.get i₀) (A.get i) := fun i => hg _ (List.get_mem A i)
  obtain ⟨u, e, he, hfl, hfix, hstep⟩ := h.exists_twist_top hf hP hg' ha hrig B
  refine ⟨u, e, he, hfl, hfix, fun Q hQ n => ?_⟩
  obtain ⟨c, hc, hface, -⟩ := exists_weight (P.coeff.support ∪ Q.coeff.support) A
  have hstep := fun t ht => hstep c (fun i => (hc i).le) (hc i₀) t ht Q hQ
  rw [hface _ Finset.subset_union_left, hface _ Finset.subset_union_right]
  set v := ∑ i, c i • A.get i with hv
  have hperp : pairing v (legVector (flips Γ w) l) = 0 := by
    rw [hv, pairing_sum_smul]
    exact Finset.sum_eq_zero fun i _ => by rw [h.pairing_legVector (hg' i), mul_zero]
  have hperp₀ := h.pairing_legVector (compatible_self _ (A.get i₀))
  -- an exponent of largest weight in the first chart gives one in the second
  have fwd : ∀ m ∈ top v P.coeff.support,
      (∀ n ∈ Q.coeff.support, pairing v n ≤ pairing v m) ∧
      m + (e * pairing (A.get i₀) m) • legVector (flips Γ w) l ∈ Q.coeff.support := by
    intro m hm
    obtain ⟨hm, hmax⟩ := mem_top.1 hm
    obtain ⟨hle, hcoeff⟩ := hstep _ hmax
    refine ⟨hle, ?_⟩
    rw [Finsupp.mem_support_iff, hcoeff _ (by
      rw [pairing_add_right, pairing_smul_right, hperp, mul_zero, add_zero]),
      pairing_add_right, pairing_smul_right, hperp₀, mul_zero, add_zero, add_sub_cancel_right]
    exact Finsupp.mem_support_iff.1 hm
  have hvn : pairing v (n - (e * pairing (A.get i₀) n) • legVector (flips Γ w) l) =
      pairing v n := by rw [pairing_sub_right, pairing_smul_right, hperp, mul_zero, sub_zero]
  constructor
  · intro hn
    obtain ⟨hn, hmax⟩ := mem_top.1 hn
    rcases P.coeff.support.eq_empty_or_nonempty with h0 | h0
    · have := (hstep (pairing v n - 1) (by simp [h0])).1 n hn
      omega
    obtain ⟨m, hm⟩ := top_nonempty (x := v) h0
    obtain ⟨hle, hmem⟩ := fwd m hm
    have heq : pairing v n = pairing v m := by
      have h1 := hle n hn
      have h2 := hmax _ hmem
      rw [pairing_add_right, pairing_smul_right, hperp, mul_zero, add_zero] at h2
      omega
    obtain ⟨-, hPmax⟩ := mem_top.1 hm
    refine mem_top.2 ⟨?_, fun p hp => ?_⟩
    · rw [Finsupp.mem_support_iff, ← (hstep _ hPmax).2 n heq]
      exact Finsupp.mem_support_iff.1 hn
    · rw [hvn, heq]
      exact hPmax p hp
  · intro hn
    obtain ⟨hle, hmem⟩ := fwd _ hn
    have hback : n - (e * pairing (A.get i₀) n) • legVector (flips Γ w) l +
        (e * pairing (A.get i₀) (n - (e * pairing (A.get i₀) n) • legVector (flips Γ w) l)) •
          legVector (flips Γ w) l = n := by
      rw [pairing_sub_right, pairing_smul_right, hperp₀, mul_zero, sub_zero, sub_add_cancel]
    rw [hback] at hmem
    exact mem_top.2 ⟨hmem, fun p hp => hvn ▸ hle p hp⟩

end ConjectureProofs.FGDuality.Cut
