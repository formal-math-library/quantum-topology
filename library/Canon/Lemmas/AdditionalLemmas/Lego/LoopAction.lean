/-
What words in half twists of neighbouring holes do to the loops in the disc with holes.
-/
import Canon.Braid.ArtinRepresentation
import Canon.Lemmas.Braid.ArtinEndomorphism
import Canon.Lemmas.Braid.MirrorHom
import Canon.Lemmas.Braid.PageCircle
import Canon.Lemmas.Braid.PageTwist
import Canon.Lemmas.AdditionalLemmas.Lego.FramedBraid

/-!
# The action of half twists on loops

A loop around the centres of the holes of the model disc has a value in the free group on the
holes.  Half twists of neighbouring holes act on the values by the automorphisms of Artin, and
twists of the holes do not change them.

## Main results

* `AdditionalLemmas.Lego.exists_loopValue`
-/

open Metric Set BordismPresentation.GenusZero Surface Braid Braid.Straighten MulOpposite

noncomputable section

namespace AdditionalLemmas.Lego

variable {k : ℕ} {g g' : ℂ ≃ₜ ℂ}

/-- The half plane on the left of the number `k + 1`, without the centres of the `k` holes. -/
def holedHalfPlane (k : ℕ) : Set ℂ :=
  {z | z.re < k + 1 ∧ ∀ i < k, holeCentre k i ≠ z}

/-- The similarity which carries the centres of the holes to the first natural numbers. -/
def pageScale (k : ℕ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.addRight ((k : ℂ) - 1)).trans (Homeomorph.mulRight₀ (1 / 2) (by norm_num))

theorem pageScale_apply (z : ℂ) : pageScale k z = (z + ((k : ℂ) - 1)) * (1 / 2) :=
  rfl

theorem pageScale_holeCentre (i : ℕ) : pageScale k (holeCentre k i) = i := by
  rw [pageScale_apply, holeCentre]
  push_cast
  ring

/-- The half plane without the centres is the page of braids. -/
theorem pageScale_mem_page_iff {z : ℂ} : pageScale k z ∈ page k ↔ z ∈ holedHalfPlane k := by
  have h1 : (pageScale k z).re = (z.re + (k - 1)) / 2 := by
    rw [pageScale_apply]
    simp
    ring
  refine and_congr (by rw [h1]; constructor <;> intro h <;> linarith) ⟨fun h i hi e => ?_,
    fun h i e => ?_⟩
  · exact h ⟨i, hi⟩ (by rw [← e, pageScale_holeCentre])
  · exact h i i.2 ((pageScale k).injective (by rw [e, pageScale_holeCentre]))

/-- The homeomorphisms which permute the centres and fix the outside keep the half plane without the
centres. -/
theorem mem_holedHalfPlane_iff (hg : g ∈ centreGroup k) {z : ℂ} :
    g z ∈ holedHalfPlane k ↔ z ∈ holedHalfPlane k := by
  refine and_congr ?_ ?_
  · rcases le_or_gt ((k : ℝ) + 1) ‖z‖ with h | h
    · rw [hg.1 z h]
    · have h' : ‖g z‖ < k + 1 := by
        by_contra h'
        rw [g.injective (hg.1 _ (not_lt.1 h'))] at h'
        exact h' h
      exact ⟨fun _ => (Complex.re_le_norm z).trans_lt h, fun _ => (Complex.re_le_norm _).trans_lt h'⟩
  · have := not_congr (hg.2 z)
    push Not at this
    exact this

/-- The point at which loops begin. -/
def outerBase (k : ℕ) : ℂ :=
  (pageScale k).symm (base k)

theorem outerBase_im : (outerBase k).im = -4 := by
  have h := congrArg Complex.im ((pageScale k).apply_symm_apply (base k))
  rw [pageScale_apply] at h
  have : (base k).im = -2 := rfl
  simp [this] at h
  rw [outerBase]
  linarith

/-- The homeomorphisms which permute the centres and fix the outside and the first point of
loops. -/
def loopGroup (k : ℕ) : Subgroup (ℂ ≃ₜ ℂ) :=
  centreGroup k ⊓ Homeomorph.fixing {outerBase k}

/-- A turn about the centre of a hole. -/
theorem turnHomeo_holeCentre_mem_loopGroup {j : ℕ} (hj : j < k) {a b : ℝ} (hab : a < b)
    (hb : b ≤ 2) (θ : ℝ) : Planar.turnHomeo (holeCentre k j) θ a b ∈ loopGroup k := by
  refine ⟨turnHomeo_holeCentre_mem hj hab hb θ, ?_⟩
  rintro _ rfl
  refine Planar.turn_of_ge hab (hb.trans ?_)
  have h := Complex.abs_im_le_norm (outerBase k - holeCentre k j)
  rw [Complex.sub_im, outerBase_im, show (holeCentre k j).im = 0 from Complex.ofReal_im _] at h
  norm_num at h
  linarith

/-- A half turn about the midpoint of two neighbouring holes. -/
theorem turnHomeo_nodeCentre_mem_loopGroup {i : ℕ} (hi : i + 1 < k) {a b : ℝ} (ha : 1 ≤ a)
    (hab : a < b) (hb : b ≤ 3) :
    Planar.turnHomeo (nodeCentre k i 2) Real.pi a b ∈ loopGroup k := by
  refine ⟨turnHomeo_nodeCentre_mem hi ha hab hb, ?_⟩
  rintro _ rfl
  refine Planar.turn_of_ge hab (hb.trans ?_)
  have h := Complex.abs_im_le_norm (outerBase k - nodeCentre k i 2)
  rw [Complex.sub_im, outerBase_im, show (nodeCentre k i 2).im = 0 from Complex.ofReal_im _] at h
  norm_num at h
  linarith

/-- A turn about the centre of a hole can be undone. -/
theorem isotopicThrough_turnHomeo_one {j : ℕ} (hj : j < k) {a b : ℝ} (hab : a < b) (hb : b ≤ 2)
    (θ : ℝ) :
    Homeomorph.IsotopicThrough (loopGroup k) (Planar.turnHomeo (holeCentre k j) θ a b) 1 := by
  have h := isotopicThrough_turnHomeo (G := loopGroup k) (c := holeCentre k j)
    (θ := fun u => (1 - u) * θ) (a := fun _ => a) (b := fun _ => b) (by fun_prop) continuous_const
    continuous_const (fun _ => hab) fun u => turnHomeo_holeCentre_mem_loopGroup hj hab hb _
  have e : Planar.turnHomeo (holeCentre k j) ((1 - (1 : unitInterval)) * θ) a b = 1 := by
    ext z
    simp [Planar.turnHomeo, Planar.turn]
  have e' : Planar.turnHomeo (holeCentre k j) ((1 - (0 : unitInterval)) * θ) a b =
      Planar.turnHomeo (holeCentre k j) θ a b := by simp
  rwa [e, e'] at h

/-- A half twist of neighbouring holes is a half turn, up to turns of the holes. -/
theorem isotopicThrough_adjacentTwist (i : Fin (k - 1)) :
    Homeomorph.IsotopicThrough (loopGroup k) (adjacentTwist k i)
      (Planar.turnHomeo (nodeCentre k i 2) Real.pi (5 / 4) (7 / 4)) := by
  have hi : (i : ℕ) + 1 < k := by omega
  have hC := isotopicThrough_turnHomeo (G := loopGroup k) (c := nodeCentre k i 2)
    (θ := fun _ => Real.pi) (a := fun u => (1 - u) * (8 / 5) + u * (5 / 4))
    (b := fun _ => 7 / 4) continuous_const (by fun_prop) (by fun_prop)
    (fun u => by nlinarith [u.2.1, u.2.2]) fun u => turnHomeo_nodeCentre_mem_loopGroup hi
      (by nlinarith [u.2.1, u.2.2]) (by nlinarith [u.2.1, u.2.2]) (by norm_num)
  simp only [Set.Icc.coe_zero, Set.Icc.coe_one, sub_zero, sub_self, one_mul, zero_mul,
    add_zero, zero_add] at hC
  have h := hC.mul ((isotopicThrough_turnHomeo_one (a := 1 / 2) (b := 3 / 5)
    (by omega : (i : ℕ) < k) (by norm_num) (by norm_num) (-Real.pi)).mul
      (isotopicThrough_turnHomeo_one (a := 1 / 2) (b := 3 / 5) hi (by norm_num) (by norm_num)
        (-Real.pi)))
  rw [mul_one, mul_one] at h
  exact h

/-- In the page this half turn is the twist of a letter. -/
theorem pageScale_turn (i : Fin (k - 1)) (z : ℂ) :
    pageScale k (Planar.turn (nodeCentre k i 2) Real.pi (5 / 4) (7 / 4) z) =
      letterMap (i, false) 1 (pageScale k z) := by
  have h1 : pageScale k z - centre (i, false) = (z - nodeCentre k i 2) / 2 := by
    rw [pageScale_apply, centre, nodeCentre]
    push_cast
    ring
  have h2 : cutoff ‖pageScale k z - centre (i, false)‖ =
      Planar.profile (5 / 4) (7 / 4) ‖z - nodeCentre k i 2‖ := by
    rw [h1, norm_div, Complex.norm_two, cutoff, Planar.profile]
    congr 2
    ring
  rw [letterMap, twist, h2, h1, Planar.turn, pageScale_apply, centre, turnAngle, cond_false,
    Real.smoothTransition.one_of_one_le le_rfl, mul_one, nodeCentre]
  push_cast
  ring

/-- A homotopy inside a set. -/
theorem homotopic_subtypeMk {X : Type*} [TopologicalSpace X] {s : Set X} {a b : X} {p q : Path a b}
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) (F : C(unitInterval × unitInterval, X))
    (hF : ∀ x, F x ∈ s) (h0 : ∀ t, F (0, t) = p t) (h1 : ∀ t, F (1, t) = q t)
    (ha : ∀ t, F (t, 0) = a) (hb : ∀ t, F (t, 1) = b) :
    (p.subtypeMk hp).Homotopic (q.subtypeMk hq) := by
  refine ⟨⟨⟨⟨fun x => ⟨F x, hF x⟩, by fun_prop⟩, fun t => Subtype.ext (h0 t),
    fun t => Subtype.ext (h1 t)⟩, fun t x hx => Subtype.ext ?_⟩⟩
  rcases hx with rfl | rfl
  · exact (ha t).trans p.source.symm
  · exact (hb t).trans p.target.symm

/-- The function `V` gives the paths of the half plane without the centres values in the free group:
it is multiplicative and invariant under homotopy, trivial on paths below the real axis, has the
generators as values on circles around the centres, and words in half twists and twists of the holes
act by the automorphisms of Artin. -/
structure IsLoopValue (V : ∀ a b : ℂ, Path a b → (FreeGroup (Fin k))ᵐᵒᵖ) : Prop where
  trans {a b c : ℂ} (p : Path a b) (q : Path b c) (hp : ∀ t, p t ∈ holedHalfPlane k)
    (hq : ∀ t, q t ∈ holedHalfPlane k) : V _ _ (p.trans q) = V _ _ p * V _ _ q
  homotopy {a b : ℂ} (p q : Path a b) (F : C(unitInterval × unitInterval, ℂ))
    (hF : ∀ x, F x ∈ holedHalfPlane k) (h0 : ∀ t, F (0, t) = p t) (h1 : ∀ t, F (1, t) = q t)
    (ha : ∀ t, F (t, 0) = a) (hb : ∀ t, F (t, 1) = b) : V _ _ p = V _ _ q
  lower {a b : ℂ} (p : Path a b) (hp : ∀ t, p t ∈ holedHalfPlane k) (h : ∀ t, (p t).im ≤ 0) :
    V _ _ p = 1
  circle (j : Fin k) {a : ℂ} (p : Path a a)
    (hp : ∀ t, p t = (pageScale k).symm (slotCircle j (1 / 8) t)) : V _ _ p = op (FreeGroup.of j)
  word (w : FreeGroup (Fin (k - 1) ⊕ Fin k)) (p q : Path (outerBase k) (outerBase k))
    (hp : ∀ t, p t ∈ holedHalfPlane k) (hq : ∀ t, q t = wordHomeo k w (p t)) :
    V _ _ q = op (artinRepresentation k (BraidGroup.mirror k (framedBraid k w).right)
      (V _ _ p).unop)

/-- A function of paths does not see a change of the names of the ends. -/
theorem value_cast {X Y : Type*} [TopologicalSpace X] (V : ∀ a b : X, Path a b → Y) {a b a' b' : X}
    (p : Path a' b') (ha : a = a') (hb : b = b') : V a b (p.cast ha hb) = V a' b' p := by
  subst ha hb
  rfl

/-- Words in half twists and twists of the holes. -/
theorem wordHomeo_mem_loopGroup (w : FreeGroup (Fin (k - 1) ⊕ Fin k)) :
    wordHomeo k w ∈ loopGroup k := by
  induction w using FreeGroup.induction_on with
  | C1 => exact map_one (wordHomeo k) ▸ one_mem _
  | of s =>
    show FreeGroup.lift _ (FreeGroup.of s) ∈ _
    rw [FreeGroup.lift_apply_of]
    rcases s with i | j
    · exact (isotopicThrough_adjacentTwist i).mem_left
    · exact turnHomeo_holeCentre_mem_loopGroup j.2 (by norm_num) (by norm_num) _
  | inv_of s h => exact map_inv (wordHomeo k) _ ▸ inv_mem h
  | mul v w hv hw => exact map_mul (wordHomeo k) v w ▸ mul_mem hv hw

/-- **The value of a loop** around the centres of the holes. -/
theorem exists_loopValue (k : ℕ) :
    ∃ V : ∀ a b : ℂ, Path a b → (FreeGroup (Fin k))ᵐᵒᵖ, IsLoopValue V := by
  obtain ⟨ψ, Ψ, hM, hH, hC, hS, hL, hA⟩ := exists_page_cocycle_artin k
  have hmem {a b : ℂ} {p : Path a b} (hp : ∀ t, p t ∈ holedHalfPlane k) (t) :
      p.map (pageScale k).continuous t ∈ page k := pageScale_mem_page_iff.2 (hp t)
  have hhom {a b : ℂ} (p q : Path a b) (F : C(unitInterval × unitInterval, ℂ))
      (hF : ∀ x, F x ∈ holedHalfPlane k) (h0 : ∀ t, F (0, t) = p t) (h1 : ∀ t, F (1, t) = q t)
      (ha : ∀ t, F (t, 0) = a) (hb : ∀ t, F (t, 1) = b) :
      Ψ _ _ (p.map (pageScale k).continuous) = Ψ _ _ (q.map (pageScale k).continuous) := by
    refine hH _ _ (hmem fun t => h0 t ▸ hF _) (hmem fun t => h1 t ▸ hF _) (homotopic_subtypeMk _ _
      ⟨fun x => pageScale k (F x), by fun_prop⟩ (fun x => pageScale_mem_page_iff.2 (hF x))
      (fun t => congrArg (pageScale k) (h0 t)) (fun t => congrArg (pageScale k) (h1 t))
      (fun t => congrArg (pageScale k) (ha t)) fun t => congrArg (pageScale k) (hb t))
  refine ⟨fun a b p => Ψ _ _ (p.map (pageScale k).continuous), fun p q hp hq => ?_, hhom,
    fun p hp h => hC _ fun t => ?_, fun j a p hp => ?_, fun w p q hp hq => ?_⟩
  · rw [Path.map_trans]
    exact hM _ _ (hmem hp) (hmem hq)
  · obtain ⟨h1, h2⟩ := hmem hp t
    refine ⟨h1, fun j hj => h2 j (Complex.ext (by simpa using hj.1) ?_)⟩
    have h3 : (pageScale k (p t)).im = (p t).im / 2 := by
      rw [pageScale_apply]
      simp
      ring
    have h4 : 0 ≤ (pageScale k (p t)).im := hj.2
    show (pageScale k (p t)).im = _
    rw [Complex.natCast_im]
    linarith [h t]
  · have h (t) : pageScale k (p t) = slotCircle j (1 / 8) t := by
      rw [hp, Homeomorph.apply_symm_apply]
    have ha : pageScale k a = (j : ℂ) - (1 / 8 : ℝ) * Complex.I := by
      rw [← p.source, h, Path.source]
    rw [← cocycle_slotCircle hM hH hC hS j (by norm_num : (0 : ℝ) < 1 / 8) le_rfl,
      ← value_cast Ψ (slotCircle j (1 / 8)) ha ha]
    exact congrArg _ (Path.ext (funext h))
  · have hb {g} (hg : g ∈ loopGroup k) : g (outerBase k) = outerBase k := hg.2 _ rfl
    have hin {g} (hg : g ∈ loopGroup k) {p q : Path (outerBase k) (outerBase k)}
        (hp : ∀ t, p t ∈ holedHalfPlane k) (hq : ∀ t, q t = g (p t)) (t) :
        q t ∈ holedHalfPlane k := hq t ▸ (mem_holedHalfPlane_iff hg.1).2 (hp t)
    have hpush {g} (hg : g ∈ loopGroup k) (p : Path (outerBase k) (outerBase k)) :
        ∃ q : Path (outerBase k) (outerBase k), ∀ t, q t = g (p t) :=
      ⟨(p.map g.continuous).cast (hb hg).symm (hb hg).symm, fun _ => rfl⟩
    have hiso {g g'} (h : Homeomorph.IsotopicThrough (loopGroup k) g g')
        (p q q' : Path (outerBase k) (outerBase k)) (hp : ∀ t, p t ∈ holedHalfPlane k)
        (hq : ∀ t, q t = g (p t)) (hq' : ∀ t, q' t = g' (p t)) :
        Ψ _ _ (q.map (pageScale k).continuous) = Ψ _ _ (q'.map (pageScale k).continuous) := by
      obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 h
      choose m hm hmF using hF
      refine hhom q q' ⟨fun x => F (x.1, p x.2), by fun_prop⟩ (fun x => ?_)
        (fun t => (h0 _).trans (hq t).symm) (fun t => (h1 _).trans (hq' t).symm) (fun t => ?_)
        fun t => ?_
      · exact hmF x.1 _ ▸ (mem_holedHalfPlane_iff (hm _).1).2 (hp _)
      · exact (congrArg (fun z => F (t, z)) p.source).trans ((hmF _ _).symm.trans (hb (hm t)))
      · exact (congrArg (fun z => F (t, z)) p.target).trans ((hmF _ _).symm.trans (hb (hm t)))
    induction w using FreeGroup.induction_on generalizing p q with
    | C1 =>
      have e : q = p := Path.ext (funext fun t => by rw [hq, map_one]; rfl)
      rw [e, map_one, SemidirectProduct.one_right, map_one, map_one]
      rfl
    | of s =>
      have hq' (t) : q t = Sum.elim (fun i : Fin (k - 1) => adjacentTwist k i)
          (fun j : Fin k => holeTwist k j) s (p t) :=
        (hq t).trans (congrArg (fun g : ℂ ≃ₜ ℂ => g (p t)) FreeGroup.lift_apply_of)
      have e : framedBraid k (FreeGroup.of s) = framedGen k s := FreeGroup.lift_apply_of
      rw [e]
      rcases s with i | j
      · let T := Planar.turnHomeo (nodeCentre k i 2) Real.pi (5 / 4) (7 / 4)
        have hT := isotopicThrough_adjacentTwist i
        obtain ⟨r, hr⟩ := hpush hT.mem_right p
        have hbase : pageScale k (outerBase k) = base k := (pageScale k).apply_symm_apply _
        let l : Path (base k) (base k) := (p.map (pageScale k).continuous).cast hbase.symm hbase.symm
        have hl : ∀ t, l t ∈ page k := hmem hp
        have hl' : ∀ t, pushLoop (letterMap (i, false) 1) (continuous_letterMap (i, false) 1)
            (letterMap_base (i, false) 1) l t ∈ page k :=
          fun t => (letterMap_mem_page_iff (i, false) _).2 (hl t)
        have h1 := hA (i, false) l hl hl'
        rw [hL _ hl, hL _ hl'] at h1
        have h2 : (r.map (pageScale k).continuous).cast hbase.symm hbase.symm =
            pushLoop (letterMap (i, false) 1) (continuous_letterMap (i, false) 1)
              (letterMap_base (i, false) 1) l :=
          Path.ext (funext fun t => (congrArg _ (hr t)).trans (pageScale_turn i (p t)))
        rw [hiso hT p q r hp hq' hr, ← value_cast Ψ _ hbase.symm hbase.symm, h2,
          ← value_cast Ψ (p.map _) hbase.symm hbase.symm, ← op_unop (Ψ _ _ (pushLoop _ _ _ l)), h1]
        refine congrArg op ?_
        rw [framedGen, Sum.elim_inl, SemidirectProduct.right_inr, BraidGroup.mirror_σ, map_inv,
          artinRepresentation, BraidGroup.lift_σ]
        rfl
      · rw [framedGen, Sum.elim_inr, SemidirectProduct.right_inl, map_one, map_one]
        exact hiso (isotopicThrough_turnHomeo_one j.2 (by norm_num) (by norm_num) _) p q p hp hq'
          fun t => rfl
    | inv_of s h =>
      have e := h q p (hin (wordHomeo_mem_loopGroup _) hp hq) fun t => by
        rw [hq, map_inv]
        exact ((wordHomeo k _).apply_symm_apply _).symm
      rw [map_inv, SemidirectProduct.inv_right, map_inv, map_inv]
      rw [e, MulOpposite.unop_op]
      exact congrArg op (MulAut.inv_apply_self _ _ _).symm
    | mul v w hv hw =>
      obtain ⟨r, hr⟩ := hpush (wordHomeo_mem_loopGroup w) p
      rw [hv r q (hin (wordHomeo_mem_loopGroup w) hp hr) fun t => by
          rw [hq, hr, map_mul]; rfl, hw p r hp hr, map_mul, SemidirectProduct.mul_right, map_mul,
        map_mul]
      rfl

end AdditionalLemmas.Lego
