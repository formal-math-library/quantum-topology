/-
The twist about the longitude of a handle from the two handles next to a curve between handles.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HumphriesChain
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Realised
import Canon.Lemmas.BordismPresentation.Generation.Proofs.TwistRelations
import Canon.Lemmas.BordismPresentation.Model.TimeReverseLaws

/-!
# The longitude twist

Let `h` and `h'` add the handles `i` and `i + 1` of the surface `M` to the surface `L`, so that
the longitudes of these handles are their belts, and let `k` join the two halves on the sides of
the curve `v` between them, so that `v` is its belt.  If the meridian twists of the new handles
cancel against the reverses, `k` absorbs the twist about `v`, and `h` carries a twist `b` of `L`
to the longitude twist of the handle `i + 1`, then `b` is realised: naturality of the belts turns
`h` and `h'` followed by the reverse of `k` into mapping cylinders, and the inverse of `b` is
`h`, the twist about `v`, the reverse of `h'` and these two mapping cylinders.

## Main results

* `BordismPresentation.Generation.vcomp_ofDiffeo_symm_eq_self`,
  `BordismPresentation.Generation.sandwich_symm_eq_id`: both signs of the cancellations.
* `BordismPresentation.Generation.ofDiffeo_symm_eq_of_handlePair`: the equation.
* `BordismPresentation.Generation.isRealised_of_handlePair`: the twist is realised.
-/

universe u

open Set CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace BordismPresentation.Generation

open BordismB Surface
open TwoBordism (Class)
open TwoBordism.Class (vcomp)

section Classes

variable {m : ℕ} {P Q : ClosedOrientedManifold m} {L K M : BordismB P Q} {h h' : Class L M}
  {k : Class K M} {a n v : CollarDiffeo M M}

/-- A class absorbing a mapping cylinder absorbs that of the inverse. -/
theorem vcomp_ofDiffeo_symm_eq_self (hk : vcomp k (Class.ofDiffeo v) = k) :
    vcomp k (Class.ofDiffeo v.symm) = k := by
  conv_lhs => rw [← hk]
  rw [Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm, Class.vcomp_id]

/-- If a class, a mapping cylinder and the reversed class cancel, so do they with the inverse
mapping cylinder. -/
theorem sandwich_symm_eq_id
    (hE : vcomp (vcomp h (Class.ofDiffeo a)) (classTimeReverse h) = Class.id L) :
    vcomp (vcomp h (Class.ofDiffeo a.symm)) (classTimeReverse h) = Class.id L := by
  have := congrArg classTimeReverse hE
  rw [classTimeReverse_id, classTimeReverse_vcomp, classTimeReverse_vcomp,
    classTimeReverse_classTimeReverse, classTimeReverse_ofDiffeo] at this
  rwa [Class.vcomp_assoc]

/-- The cancellation is carried along a naturality of `h` and `k` by a map which conjugates the
one mapping cylinder to the other. -/
theorem sandwich_eq_id_of_conj {φ : CollarDiffeo M M} {q : CollarDiffeo L K}
    (hφ : vcomp h (Class.ofDiffeo φ) = vcomp (Class.ofDiffeo q) k)
    (hconj : Class.ofDiffeo (a.trans φ) = Class.ofDiffeo (φ.trans n))
    (hE : vcomp (vcomp h (Class.ofDiffeo a)) (classTimeReverse h) = Class.id L) :
    vcomp (vcomp k (Class.ofDiffeo n)) (classTimeReverse k) = Class.id K := by
  have e : k = vcomp (Class.ofDiffeo q.symm) (vcomp h (Class.ofDiffeo φ)) := by
    rw [hφ, ← Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm', Class.id_vcomp]
  have e' : vcomp (Class.ofDiffeo φ) (vcomp (Class.ofDiffeo n) (Class.ofDiffeo φ.symm)) =
      Class.ofDiffeo a := by
    rw [← Class.vcomp_assoc, Class.vcomp_ofDiffeo φ n, ← hconj, ← Class.vcomp_ofDiffeo,
      Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm, Class.vcomp_id]
  rw [e, classTimeReverse_vcomp, classTimeReverse_vcomp, classTimeReverse_ofDiffeo,
    classTimeReverse_ofDiffeo, show q.symm.symm = q from CollarDiffeo.ext fun _ => rfl]
  calc _ = vcomp (Class.ofDiffeo q.symm)
        (vcomp (vcomp (vcomp h
          (vcomp (Class.ofDiffeo φ) (vcomp (Class.ofDiffeo n) (Class.ofDiffeo φ.symm))))
          (classTimeReverse h)) (Class.ofDiffeo q)) := by simp only [Class.vcomp_assoc]
    _ = _ := by rw [e', hE, Class.id_vcomp, Class.vcomp_ofDiffeo_symm']

/-- If `h` followed by the inverse twists about `v` and `n` is `k` after a mapping cylinder, `k`
absorbs the former and cancels against the latter, then `h` followed by the reverse of `k` is
that mapping cylinder. -/
theorem vcomp_classTimeReverse_eq {q : CollarDiffeo L K}
    (hψ : vcomp h (vcomp (Class.ofDiffeo v.symm) (Class.ofDiffeo n.symm)) =
      vcomp (Class.ofDiffeo q) k)
    (hB : vcomp k (Class.ofDiffeo v) = k)
    (hE : vcomp (vcomp k (Class.ofDiffeo n)) (classTimeReverse k) = Class.id K) :
    vcomp h (classTimeReverse k) = Class.ofDiffeo q := by
  have hv : vcomp (Class.ofDiffeo v.symm) (classTimeReverse k) = classTimeReverse k := by
    rw [← classTimeReverse_ofDiffeo, ← classTimeReverse_vcomp, hB]
  have e : vcomp h (Class.ofDiffeo v.symm) =
      vcomp (Class.ofDiffeo q) (vcomp k (Class.ofDiffeo n)) := by
    rw [← Class.vcomp_assoc, ← hψ, Class.vcomp_assoc, Class.vcomp_assoc,
      Class.vcomp_ofDiffeo_symm', Class.vcomp_id]
  rw [← hv, ← Class.vcomp_assoc, e, Class.vcomp_assoc, hE, Class.vcomp_id]

end Classes

section Pair

variable {P Q : ClosedOrientedManifold 1} [IsEmpty P.carrier] [IsEmpty Q.carrier]
  {L K M : BordismB P Q} {h h' : Class L M} {k : Class K M} {g i : ℕ}
  {A B V : ℕ → Set M.carrier} {a n v a' o : CollarDiffeo M M} {b : CollarDiffeo L L}

/-- The member of the inverse is the inverse. -/
theorem toMember_symm (p : CollarDiffeo M M) : toMember p.symm = (toMember p)⁻¹ :=
  Subtype.ext (Homeomorph.ext fun _ => rfl)

/-- One side of the equation: a handle with longitude `c` next to the curve `d`, followed by the
reverse of the join along `d`, is the mapping cylinder given by the naturality of the belts, and
so is the handle followed by the inverse twists. -/
theorem exists_ofDiffeo_eq_of_carry {cm c d : Set M.carrier}
    (hS : IsOfType M.carrier g 0 0) (hg : 1 ≤ g)
    (ha : IsDehnTwist M.orientation ∅ cm (QuotientGroup.mk (toMember a)))
    (hn : IsDehnTwist M.orientation ∅ c (QuotientGroup.mk (toMember n)))
    (hv : IsDehnTwist M.orientation ∅ d (QuotientGroup.mk (toMember v)))
    (hm : IsSimpleClosedCurve cm) (hc : IsSimpleClosedCurve c) (hd : IsSimpleClosedCurve d)
    (hmc : CrossOnce cm c) (hcd : CrossOnce c d) (hmd : Disjoint cm d)
    (hF : ∀ p : CollarDiffeo M M, IsotopicWithCompactSupport (p '' c) d →
      ∃ q : CollarDiffeo L K, vcomp h (Class.ofDiffeo p) = vcomp (Class.ofDiffeo q) k)
    (hE : vcomp (vcomp h (Class.ofDiffeo a)) (classTimeReverse h) = Class.id L)
    (hB : vcomp k (Class.ofDiffeo v) = k) :
    ∃ q : CollarDiffeo L K, vcomp h (classTimeReverse k) = Class.ofDiffeo q ∧
      vcomp h (vcomp (Class.ofDiffeo v.symm) (Class.ofDiffeo n.symm)) =
        vcomp (Class.ofDiffeo q) k := by
  obtain ⟨φ, hφ, hφi⟩ := exists_carry_of_disjoint hS ha hn hv hc hd hcd hmd
  obtain ⟨qφ, hqφ⟩ := hF φ hφi
  obtain ⟨ψ, hψ, hψi⟩ := exists_carry hS hn hv hc hd hcd
  obtain ⟨q, hq⟩ := hF ψ hψi
  have hψe : vcomp (Class.ofDiffeo v.symm) (Class.ofDiffeo n.symm) = Class.ofDiffeo ψ := by
    rw [Class.vcomp_ofDiffeo]
    refine ofDiffeo_eq_of_mk_eq ?_
    rw [toMember_trans, QuotientGroup.mk_mul, toMember_symm, toMember_symm, hψ,
      QuotientGroup.mk_inv, QuotientGroup.mk_inv]
  rw [← hψe] at hq
  refine ⟨q, vcomp_classTimeReverse_eq hq hB (sandwich_eq_id_of_conj hqφ ?_ hE), hq⟩
  refine ofDiffeo_eq_of_mk_eq ?_
  rw [toMember_trans, toMember_trans, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hφ]
  have hav := commute_of_isDehnTwist hS hg ha hv hd hmd
  have br := braid_of_isDehnTwist hS hg ha hn hm hc hmc
  set A := (QuotientGroup.mk (toMember a) : Mod M.orientation (∅ : Set M.carrier))
  set N := (QuotientGroup.mk (toMember n) : Mod M.orientation (∅ : Set M.carrier))
  set W := (QuotientGroup.mk (toMember v) : Mod M.orientation (∅ : Set M.carrier))
  have e : N⁻¹ * A * N = A * N * A⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq, mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      ← mul_assoc, br]
  calc A⁻¹ * N⁻¹ * W⁻¹ * A = A⁻¹ * N⁻¹ * A * W⁻¹ := by
        rw [mul_assoc (A⁻¹ * N⁻¹), ← (hav.inv_right).eq, ← mul_assoc]
    _ = A⁻¹ * (N⁻¹ * A * N) * N⁻¹ * W⁻¹ := by group
    _ = N * (A⁻¹ * N⁻¹ * W⁻¹) := by rw [e]; group

/-- **The equation of the longitude twist**, for two handles with longitudes `c`, `c'` and
meridians `cm`, `cm'` on the two sides of the curve `d`. -/
theorem ofDiffeo_symm_eq_of_adjacent {cm c cm' c' d : Set M.carrier}
    (hS : IsOfType M.carrier g 0 0) (hg : 1 ≤ g)
    (ha : IsDehnTwist M.orientation ∅ cm (QuotientGroup.mk (toMember a)))
    (hn : IsDehnTwist M.orientation ∅ c (QuotientGroup.mk (toMember n)))
    (hv : IsDehnTwist M.orientation ∅ d (QuotientGroup.mk (toMember v)))
    (ha' : IsDehnTwist M.orientation ∅ cm' (QuotientGroup.mk (toMember a')))
    (ho : IsDehnTwist M.orientation ∅ c' (QuotientGroup.mk (toMember o)))
    (hm : IsSimpleClosedCurve cm) (hcc : IsSimpleClosedCurve c) (hm' : IsSimpleClosedCurve cm')
    (hcc' : IsSimpleClosedCurve c') (hd : IsSimpleClosedCurve d)
    (hmc : CrossOnce cm c) (hcd : CrossOnce c d) (hmd : Disjoint cm d)
    (hmc' : CrossOnce cm' c') (hcd' : CrossOnce c' d) (hmd' : Disjoint cm' d)
    (hF : ∀ p : CollarDiffeo M M, IsotopicWithCompactSupport (p '' c) d →
      ∃ q : CollarDiffeo L K, vcomp h (Class.ofDiffeo p) = vcomp (Class.ofDiffeo q) k)
    (hF' : ∀ p : CollarDiffeo M M, IsotopicWithCompactSupport (p '' c') d →
      ∃ q : CollarDiffeo L K, vcomp h' (Class.ofDiffeo p) = vcomp (Class.ofDiffeo q) k)
    (hE : vcomp (vcomp h (Class.ofDiffeo a)) (classTimeReverse h) = Class.id L)
    (hE' : vcomp (vcomp h' (Class.ofDiffeo a')) (classTimeReverse h') = Class.id L)
    (hB : vcomp k (Class.ofDiffeo v) = k)
    (hL : vcomp h (Class.ofDiffeo o) = vcomp (Class.ofDiffeo b) h) :
    Class.ofDiffeo b.symm = vcomp (vcomp (vcomp h (Class.ofDiffeo v)) (classTimeReverse h'))
      (vcomp (vcomp h' (classTimeReverse k)) (vcomp k (classTimeReverse h))) := by
  obtain ⟨q, hq, -⟩ := exists_ofDiffeo_eq_of_carry hS hg ha hn hv hm hcc hd hmc hcd hmd hF hE hB
  obtain ⟨q', hq', hψ'⟩ := exists_ofDiffeo_eq_of_carry hS hg ha' ho hv hm' hcc' hd hmc' hcd'
    hmd' hF' hE' hB
  have hq₂ : vcomp k (classTimeReverse h) = Class.ofDiffeo q.symm := by
    rw [← classTimeReverse_ofDiffeo, ← hq, classTimeReverse_vcomp,
      classTimeReverse_classTimeReverse]
  -- the reverse of the second handle after the twist about the curve between
  have hvo : vcomp (Class.ofDiffeo v) (classTimeReverse h') =
      vcomp (Class.ofDiffeo o.symm) (vcomp (classTimeReverse k) (Class.ofDiffeo q'.symm)) := by
    have := congrArg classTimeReverse hψ'
    rw [classTimeReverse_vcomp, classTimeReverse_vcomp, classTimeReverse_vcomp,
      classTimeReverse_ofDiffeo, classTimeReverse_ofDiffeo, classTimeReverse_ofDiffeo,
      show v.symm.symm = v from CollarDiffeo.ext fun _ => rfl,
      show o.symm.symm = o from CollarDiffeo.ext fun _ => rfl, Class.vcomp_assoc] at this
    rw [← this, ← Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm', Class.id_vcomp]
  have hL' : vcomp h (Class.ofDiffeo o.symm) = vcomp (Class.ofDiffeo b.symm) h := by
    calc vcomp h (Class.ofDiffeo o.symm)
        = vcomp (vcomp (Class.ofDiffeo b.symm) (vcomp (Class.ofDiffeo b) h))
            (Class.ofDiffeo o.symm) := by
          rw [← Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm', Class.id_vcomp]
      _ = _ := by
          rw [← hL, Class.vcomp_assoc, Class.vcomp_assoc, Class.vcomp_ofDiffeo_symm,
            Class.vcomp_id]
  rw [hq', hq₂, Class.vcomp_assoc h, hvo]
  simp only [← Class.vcomp_assoc]
  rw [hL']
  simp only [Class.vcomp_assoc]
  rw [← Class.vcomp_assoc h (classTimeReverse k), hq,
    ← Class.vcomp_assoc (Class.ofDiffeo q'.symm), Class.vcomp_ofDiffeo_symm', Class.id_vcomp,
    Class.vcomp_ofDiffeo_symm, Class.vcomp_id]

/-- **The equation of the longitude twist** for neighbours in a chain of handles. -/
theorem ofDiffeo_symm_eq_of_handlePair (hS : IsOfType M.carrier g 0 0)
    (hc : IsHandleCurves g A B V) (hi : i + 1 < g)
    (ha : IsDehnTwist M.orientation ∅ (A i) (QuotientGroup.mk (toMember a)))
    (hn : IsDehnTwist M.orientation ∅ (B i) (QuotientGroup.mk (toMember n)))
    (hv : IsDehnTwist M.orientation ∅ (V i) (QuotientGroup.mk (toMember v)))
    (ha' : IsDehnTwist M.orientation ∅ (A (i + 1)) (QuotientGroup.mk (toMember a')))
    (ho : IsDehnTwist M.orientation ∅ (B (i + 1)) (QuotientGroup.mk (toMember o)))
    (hF : ∀ p : CollarDiffeo M M, IsotopicWithCompactSupport (p '' B i) (V i) →
      ∃ q : CollarDiffeo L K, vcomp h (Class.ofDiffeo p) = vcomp (Class.ofDiffeo q) k)
    (hF' : ∀ p : CollarDiffeo M M, IsotopicWithCompactSupport (p '' B (i + 1)) (V i) →
      ∃ q : CollarDiffeo L K, vcomp h' (Class.ofDiffeo p) = vcomp (Class.ofDiffeo q) k)
    (hE : vcomp (vcomp h (Class.ofDiffeo a)) (classTimeReverse h) = Class.id L)
    (hE' : vcomp (vcomp h' (Class.ofDiffeo a')) (classTimeReverse h') = Class.id L)
    (hB : vcomp k (Class.ofDiffeo v) = k)
    (hL : vcomp h (Class.ofDiffeo o) = vcomp (Class.ofDiffeo b) h) :
    Class.ofDiffeo b.symm = vcomp (vcomp (vcomp h (Class.ofDiffeo v)) (classTimeReverse h'))
      (vcomp (vcomp h' (classTimeReverse k)) (vcomp k (classTimeReverse h))) :=
  ofDiffeo_symm_eq_of_adjacent hS (by omega) ha hn hv ha' ho
    (hc.isSimpleClosedCurve_a i (by omega)) (hc.isSimpleClosedCurve_b i (by omega))
    (hc.isSimpleClosedCurve_a (i + 1) hi) (hc.isSimpleClosedCurve_b (i + 1) hi)
    (hc.isSimpleClosedCurve_v i hi) (hc.crossOnce_ab i (by omega)) (hc.crossOnce_bv i hi)
    (hc.disjoint_av i (by omega) i hi) (hc.crossOnce_ab (i + 1) hi) (hc.crossOnce_vb i hi).symm
    (hc.disjoint_av (i + 1) hi i hi) hF hF' hE hE' hB hL

end Pair

section Realised

variable {G₀ : Type u} {ob : G₀ → (BordismBicat 1).carrier}
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {gen : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b →
    ((BordismBicat 1).evalWord ob a ⟶ (BordismBicat 1).evalWord ob b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u}
  {t : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence ob gen f ⟶ (BordismBicat 1).evalSentence ob gen g)}
  {x y : FreeMonoidalCategory G₀} [IsEmpty ((BordismBicat 1).evalWord ob x).as.carrier]
  [IsEmpty ((BordismBicat 1).evalWord ob y).as.carrier] {fL fK fM : BinarySentence G₁ x y}

/-- **The twist about the longitude is realised.** -/
theorem isRealised_of_handlePair {g i : ℕ} {A B V : ℕ → Set (valueBordism ob gen fM).carrier}
    (hS : IsOfType (valueBordism ob gen fM).carrier g 0 0) (hc : IsHandleCurves g A B V)
    (hi : i + 1 < g)
    (hrev : ∀ {f f' : BinarySentence G₁ x y}
      {c : (BordismBicat 1).evalSentence ob gen f ⟶ (BordismBicat 1).evalSentence ob gen f'},
      IsParagraphValue (BordismBicat 1) ob gen t f f' c →
        IsParagraphValue (BordismBicat 1) ob gen t f' f (classTimeReverse c))
    {h h' : Class (valueBordism ob gen fL) (valueBordism ob gen fM)}
    {k : Class (valueBordism ob gen fK) (valueBordism ob gen fM)}
    (hh : IsParagraphValue (BordismBicat 1) ob gen t fL fM h)
    (hh' : IsParagraphValue (BordismBicat 1) ob gen t fL fM h')
    (hk : IsParagraphValue (BordismBicat 1) ob gen t fK fM k)
    {a n v a' o : CollarDiffeo (valueBordism ob gen fM) (valueBordism ob gen fM)}
    {b : CollarDiffeo (valueBordism ob gen fL) (valueBordism ob gen fL)}
    (ha : IsDehnTwist (valueBordism ob gen fM).orientation ∅ (A i) (QuotientGroup.mk (toMember a)))
    (hn : IsDehnTwist (valueBordism ob gen fM).orientation ∅ (B i) (QuotientGroup.mk (toMember n)))
    (hv : IsDehnTwist (valueBordism ob gen fM).orientation ∅ (V i) (QuotientGroup.mk (toMember v)))
    (hvr : IsRealised ob gen t fM fM v)
    (ha' : IsDehnTwist (valueBordism ob gen fM).orientation ∅ (A (i + 1))
      (QuotientGroup.mk (toMember a')))
    (ho : IsDehnTwist (valueBordism ob gen fM).orientation ∅ (B (i + 1))
      (QuotientGroup.mk (toMember o)))
    (hF : ∀ p : CollarDiffeo (valueBordism ob gen fM) (valueBordism ob gen fM),
      IsotopicWithCompactSupport (p '' B i) (V i) →
      ∃ q : CollarDiffeo (valueBordism ob gen fL) (valueBordism ob gen fK),
        vcomp h (Class.ofDiffeo p) = vcomp (Class.ofDiffeo q) k)
    (hF' : ∀ p : CollarDiffeo (valueBordism ob gen fM) (valueBordism ob gen fM),
      IsotopicWithCompactSupport (p '' B (i + 1)) (V i) →
      ∃ q : CollarDiffeo (valueBordism ob gen fL) (valueBordism ob gen fK),
        vcomp h' (Class.ofDiffeo p) = vcomp (Class.ofDiffeo q) k)
    (hE : vcomp (vcomp h (Class.ofDiffeo a)) (classTimeReverse h) = Class.id _)
    (hE' : vcomp (vcomp h' (Class.ofDiffeo a')) (classTimeReverse h') = Class.id _)
    (hB : vcomp k (Class.ofDiffeo v) = k)
    (hL : vcomp h (Class.ofDiffeo o) = vcomp (Class.ofDiffeo b) h) :
    IsRealised ob gen t fL fL b := by
  have key : IsParagraphValue (BordismBicat 1) ob gen t fL fL (Class.ofDiffeo b.symm) :=
    ofDiffeo_symm_eq_of_handlePair hS hc hi ha hn hv ha' ho hF hF' hE hE' hB hL ▸
      ((hh.comp hvr.1).comp (hrev hh')).comp ((hh'.comp (hrev hk)).comp (hk.comp (hrev hh)))
  refine ⟨?_, key⟩
  exact (congrArg (IsParagraphValue (BordismBicat 1) ob gen t fL fL)
    ((classTimeReverse_ofDiffeo b.symm).trans
      (congrArg Class.ofDiffeo (CollarDiffeo.ext fun _ => rfl)))).mp (hrev key)

end Realised

end BordismPresentation.Generation
