import Canon.CobordismSingularities.ConeModel
import Canon.Lemmas.CobordismSingularities.Bend

/-!
# Bending a framed stratum that is a cylinder

A stratum of a link is a framed bordism with corners that is a cylinder in a box direction `p`:
the coordinates before `p` are `1/2` on it and translations in the direction `p` preserve it.
Bent along the curve of a cone it gives a stratum of the cone, with one more corner coordinate.

## Main definitions

* `CobordismSingularities.moveTime p τ z`: a triple with one time moved.

## Main results

* `CobordismSingularities.IsStratum.bend`: the bent graphs of a cylindrical stratum form a
  stratum.
-/

open Bundle HigherBord

namespace CobordismSingularities

section Graph

variable {X : Type} {F : Type} {E : X → Type} {d l : ℕ}

/-- A triple with the time in the direction `p` moved to `τ`. -/
def moveTime (p : Fin d) (τ : ℝ) (z : GraphInf F E d l) : GraphInf F E d l :=
  (((z.1.1.1, (Function.update z.1.1.2.1 p τ, z.1.1.2.2)), z.1.2), z.2)

/-- Moving the time first does not change the bent triple. -/
theorem bendPoint_moveTime (p : Fin d) (s τ : ℝ) (z : GraphInf F E d l) :
    bendPoint p s (moveTime p τ z) = bendPoint p s z :=
  Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (Function.update_idem _ _ _) rfl)) rfl) rfl

end Graph

variable {r n j c m : ℕ} {L : Type} {K K' : Fin n → ℕ}

/-- The graph of a framing of a part in the orthant that is a cylinder makes the double one: the
times before `p` are `1/2` on all of it and moving along `p` keeps it. -/
theorem cylinder_of_isFramedGraph {σ : PBordSimplex r (n - j) n K 0} (p : Fin n)
    {G : Set (StratumGraph n j L 0)} (hsym : IsWallSymmetric σ.M c) (hG : IsFramedGraph σ c G)
    (hhalf : ∀ z ∈ G, ∀ i, i < p → z.1.1.2.1 i = 1 / 2)
    (hinv : ∀ z ∈ G, ∀ τ, (∀ s, (σ.I p).a 0 s < τ ∧ τ < (σ.I p).b (Fin.last (K p)) s) →
      moveTime p τ z ∈ G) :
    ∀ x ∈ σ.M, (∀ i, i < p → x.2.1 i = 1 / 2) ∧
      ∀ τ, (∀ s, (σ.I p).a 0 s < τ ∧ τ < (σ.I p).b (Fin.last (K p)) s) →
        ((x.1, Function.update x.2.1 p τ, x.2.2) : Total r n 0) ∈ σ.M := by
  -- reflect the negative ones of the first `b` coordinates
  suffices H : ∀ b x, x ∈ σ.M → (∀ q : Fin r, b ≤ (q : ℕ) → (q : ℕ) < c → 0 ≤ x.1 q) →
      (∀ i, i < p → x.2.1 i = 1 / 2) ∧
        ∀ τ, (∀ s, (σ.I p).a 0 s < τ ∧ τ < (σ.I p).b (Fin.last (K p)) s) →
          ((x.1, Function.update x.2.1 p τ, x.2.2) : Total r n 0) ∈ σ.M from
    fun x hx => H c x hx fun q h1 h2 => absurd h2 h1.not_gt
  intro b
  induction b with
  | zero =>
    intro x hx hpos
    obtain ⟨F, -, -, rfl⟩ := hG
    have hq : ((x, 0) : Total r n 0 × ((Fin r → ℝ) × (Fin n → ℝ))) ∈ cornerBundle σ.M c :=
      ⟨⟨hx, Submodule.zero_mem _⟩, fun q hq => hpos q (Nat.zero_le _) hq⟩
    refine ⟨hhalf _ ⟨⟨_, hq⟩, rfl⟩, fun τ hτ => ?_⟩
    obtain ⟨q', hq'⟩ := hinv _ ⟨⟨_, hq⟩, rfl⟩ τ hτ
    have e : Total.toInf q'.1.1 =
        Total.toInf (x.1, Function.update x.2.1 p τ, x.2.2) :=
      congrArg (fun y => y.1.1) hq'
    exact Total.toInf_injective e ▸ q'.2.1.1
  | succ b ih =>
    intro x hx hpos
    by_cases hb : ∃ q : Fin r, (q : ℕ) = b ∧ (q : ℕ) < c ∧ x.1 q < 0
    · obtain ⟨q, hqb, hqc, hneg⟩ := hb
      obtain ⟨h1, h2⟩ := ih _ (hsym x hx q hqc) fun q' h1 h2 => by
        by_cases h : q' = q
        · subst h
          show 0 ≤ Function.update x.1 q' (-(x.1 q')) q'
          rw [Function.update_self]
          linarith
        · show 0 ≤ Function.update x.1 q (-(x.1 q)) q'
          rw [Function.update_of_ne h]
          exact hpos q' (by
            rcases h1.eq_or_lt with he | hlt
            · exact absurd (Fin.ext (he.symm.trans hqb.symm)) h
            · exact hlt) h2
      refine ⟨h1, fun τ hτ => ?_⟩
      have := hsym _ (h2 τ hτ) q hqc
      simpa using this
    · refine ih x hx fun q h1 h2 => ?_
      rcases h1.eq_or_lt with he | hlt
      · exact not_lt.1 fun hneg => hb ⟨q, he.symm, h2, hneg⟩
      · exact hpos q hlt h2

/-- A vector along the direction `p` is vertical on a family invariant under moving along it. -/
theorem single_mem_verticalSpace {d k : ℕ} {I : Fin d → ℕ} (σ : PBordSimplex r k d I 0)
    (p : Fin d) {x : Total r d 0} (hx : x ∈ σ.M)
    (hinv : ∀ τ, (∀ s, (σ.I p).a 0 s < τ ∧ τ < (σ.I p).b (Fin.last (I p)) s) →
      ((x.1, Function.update x.2.1 p τ, x.2.2) : Total r d 0) ∈ σ.M) :
    ((0, Pi.single p 1) : (Fin r → ℝ) × (Fin d → ℝ)) ∈ verticalSpace σ.M x := by
  show ((0 : Fin r → ℝ), (Pi.single p (1 : ℝ) : Fin d → ℝ), (0 : Fin (0 + 1) → ℝ)) ∈
    tangentSpace (Total.toAmbient '' σ.M) x.toAmbient
  refine mem_tangentSpace_of_hasDerivAt (hasDerivAt_line x.toAmbient _) (by simp) ?_
  have hopen : ∀ᶠ t in nhds (0 : ℝ), (σ.I p).a 0 x.2.2 < x.2.1 p + t ∧
      x.2.1 p + t < (σ.I p).b (Fin.last (I p)) x.2.2 := by
    have hb := σ.subset_box x hx p
    exact ((isOpen_Ioo.preimage (continuous_const.add continuous_id)).mem_nhds
      (show x.2.1 p + (0 : ℝ) ∈ Set.Ioo _ _ by simpa using hb))
  filter_upwards [hopen] with t ht
  refine ⟨_, hinv (x.2.1 p + t) fun s => ?_, ?_⟩
  · rw [Subsingleton.elim s x.2.2]
    exact ht
  · refine Prod.ext (by simp [Total.toAmbient]) (Prod.ext ?_ (by simp [Total.toAmbient]))
    funext i
    by_cases hi : i = p
    · subst hi
      simp [Total.toAmbient]
    · simp [Total.toAmbient, hi]

/-- The bent graphs of a stratum that is a cylinder in the direction `p` form a stratum with one
more corner coordinate. -/
theorem IsStratum.bend (p : Fin n) {I : ∀ d, IntSimplex (K d) 0} {J : ∀ d, IntSimplex (K' d) 0}
    {G : Fin m → Set (StratumGraph n j L 0)} (h : IsStratum c I G) {τ₀ : ℝ}
    (hhalf : ∀ β, ∀ z ∈ G β, ∀ i, i < p → z.1.1.2.1 i = 1 / 2)
    (hinv : ∀ β, ∀ z ∈ G β, ∀ τ, (∀ s, (I p).a 0 s < τ ∧ τ < (I p).b (Fin.last (K p)) s) →
      moveTime p τ z ∈ G β)
    (hcut : ∀ s, ∃ q, (I p).a q s ≤ τ₀ ∧ τ₀ ≤ (I p).b q s)
    (hbox : ∀ s, (I p).a 0 s < τ₀ ∧ τ₀ < (I p).b (Fin.last (K p)) s)
    (havoid : ∀ i, i < p → ∀ q s, ¬((J i).a q s ≤ 1 / 2 ∧ 1 / 2 ≤ (J i).b q s))
    (houter : ∀ q s, (J p).b q s ≤ 1 / 4 ∨ 3 / 4 ≤ (J p).a q s)
    (hspan : ∀ s, (J p).a 0 s = 0 ∧ (J p).b (Fin.last (K' p)) s = 1)
    (hrefines : ∀ i, p < i → ∀ q s, ∃ q', (I i).a q' s ≤ (J i).a q s ∧
      (J i).b q s ≤ (I i).b q' s)
    (hsame : ∀ i, i ≠ p → ∀ s, (J i).a 0 s = (I i).a 0 s ∧
      (J i).b (Fin.last (K' i)) s = (I i).b (Fin.last (K i)) s) :
    IsStratum (c + 1) J fun β => bendGraph p (G β) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  have hcyl := fun β => cylinder_of_isFramedGraph p (hσ β).2.1 (hσ β).2.2 (hhalf β)
    (by rw [(hσ β).1]; exact hinv β)
  have hbend : ∀ β, IsBendable (σ β) p τ₀ J := by
    intro β
    unfold IsBendable
    rw [(hσ β).1]
    exact ⟨fun x hx => (hcyl β x hx).1, hcut, hbox, havoid, houter, hspan, hrefines, hsame⟩
  refine ⟨r + 1, fun β => (hbend β).bend, fun β β' hne => Set.disjoint_left.2 fun x hx hx' =>
    Set.disjoint_left.1 (hdisj hne) hx.1 hx'.1, fun β => ⟨rfl, fun x hx q hq => ?_, ?_⟩⟩
  · -- the reflections
    revert hq
    refine Fin.cases (fun _ => neg_mem_bentSet hx) (fun q hq => ?_) q
    obtain ⟨h1, h2, h3⟩ := hx
    refine ⟨?_, h2, ?_⟩
    · have e : bendSlicePoint p τ₀ (Function.update x.1 q.succ (-(x.1 q.succ)), x.2) =
          (Function.update (bendSlicePoint p τ₀ x).1 q (-((bendSlicePoint p τ₀ x).1 q)),
            (bendSlicePoint p τ₀ x).2) :=
        Prod.ext (funext fun i => by
          by_cases hi : i = q
          · subst hi
            simp [bendSlicePoint]
          · simp [bendSlicePoint, hi]) rfl
      rw [e]
      exact (hσ β).2.1 _ h1 q (by simpa using hq)
    · simpa [Function.update_of_ne (Fin.succ_ne_zero q).symm] using h3
  -- the framing of the part in the orthant
  obtain ⟨F, hF, hlin, hGF⟩ := (hσ β).2.2
  have hone : ∀ q : cornerBundle (bentSet (σ β) p τ₀) (c + 1), 0 ≤ q.1.1.1 0 :=
    fun q => q.2.2 0 (Nat.succ_pos c)
  have hvert : ∀ {x : Total (r + 1) n 0} (_ : x ∈ bentSet (σ β) p τ₀) (_ : 0 ≤ x.1 0)
      (v : (Fin (r + 1) → ℝ) × (Fin n → ℝ)),
      v ∈ verticalSpace (bentSet (σ β) p τ₀) x ↔
        v.2 p = deriv coneRise (x.1 0 + x.2.1 p - 1 / 2) * (v.1 0 + v.2 p) ∧
          ((fun i => v.1 i.succ, Function.update v.2 p 0) : (Fin r → ℝ) × (Fin n → ℝ)) ∈
            verticalSpace (σ β).M (bendSlicePoint p τ₀ x) := by
    intro x hx hx0 v
    have := (hbend β).mem_verticalSpace hx (Or.inl rfl)
      (show -(1 / 2) < 1 * x.1 0 by linarith) v
    simpa using this
  have hsingle : ∀ {x : Total (r + 1) n 0} (_ : x ∈ bentSet (σ β) p τ₀),
      ((0, Pi.single p 1) : (Fin r → ℝ) × (Fin n → ℝ)) ∈
        verticalSpace (σ β).M (bendSlicePoint p τ₀ x) := fun hx =>
    single_mem_verticalSpace (σ β) p hx.1 (hcyl β _ hx.1).2
  have hsum : ∀ (v : (Fin (r + 1) → ℝ) × (Fin n → ℝ)) (w : ℝ),
      ((fun i => v.1 i.succ, Function.update v.2 p w) : (Fin r → ℝ) × (Fin n → ℝ)) =
        (fun i => v.1 i.succ, Function.update v.2 p 0) + w • (0, Pi.single p 1) := by
    intro v w
    refine Prod.ext (by simp) (funext fun i => ?_)
    by_cases hi : i = p
    · subst hi
      simp
    · simp [hi]
  let sliceVector : (Fin (r + 1) → ℝ) × (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ) :=
    fun v => (fun i => v.1 i.succ, Function.update v.2 p (v.1 0 + v.2 p))
  have hslice : ∀ {x : Total (r + 1) n 0} (_ : x ∈ bentSet (σ β) p τ₀) (_ : 0 ≤ x.1 0)
      {v : (Fin (r + 1) → ℝ) × (Fin n → ℝ)}, v ∈ verticalSpace (bentSet (σ β) p τ₀) x →
      sliceVector v ∈ verticalSpace (σ β).M (bendSlicePoint p τ₀ x) := by
    intro x hx hx0 v hv
    show ((fun i => v.1 i.succ, Function.update v.2 p (v.1 0 + v.2 p)) :
      (Fin r → ℝ) × (Fin n → ℝ)) ∈ _
    rw [hsum]
    exact Submodule.add_mem _ ((hvert hx hx0 v).1 hv).2 (Submodule.smul_mem _ _ (hsingle hx))
  let φ : cornerBundle (bentSet (σ β) p τ₀) (c + 1) → cornerBundle (σ β).M c := fun q =>
    ⟨(bendSlicePoint p τ₀ q.1.1, sliceVector q.1.2),
      ⟨q.2.1.1.1, hslice q.2.1.1 (hone q) q.2.1.2⟩,
      fun i hi => q.2.2 i.succ (by simpa using hi)⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_pi fun i : Fin r => (continuous_apply i.succ).comp
        (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        (((continuous_fst.comp (continuous_snd.comp (continuous_fst.comp
          continuous_subtype_val))).update p continuous_const).prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_fst.comp
            continuous_subtype_val))))
    · exact (continuous_pi fun i : Fin r => (continuous_apply i.succ).comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))).prodMk
        ((continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).update p
          (((continuous_apply (0 : Fin (r + 1))).comp (continuous_fst.comp (continuous_snd.comp
            continuous_subtype_val))).add
            ((continuous_apply p).comp (continuous_snd.comp (continuous_snd.comp
              continuous_subtype_val)))))
  refine ⟨F ∘ φ, hF.comp hφ, fun x hx hpos => ?_, ?_⟩
  · have hx0 : 0 ≤ x.1 0 := hpos 0 (Nat.succ_pos c)
    obtain ⟨a, e, he⟩ := hlin (bendSlicePoint p τ₀ x) hx.1 fun i hi =>
      hpos i.succ (by simpa using hi)
    let b := deriv coneRise (x.1 0 + x.2.1 p - 1 / 2)
    have hinvFun : ∀ w ∈ verticalSpace (σ β).M (bendSlicePoint p τ₀ x),
        ((Fin.cons (w.2 p - b * w.2 p) w.1, Function.update w.2 p (b * w.2 p)) :
          (Fin (r + 1) → ℝ) × (Fin n → ℝ)) ∈ verticalSpace (bentSet (σ β) p τ₀) x := by
      intro w hw
      refine (hvert hx hx0 _).2 ⟨by simp [b], ?_⟩
      have : ((fun i => (Fin.cons (w.2 p - b * w.2 p) w.1 : Fin (r + 1) → ℝ) i.succ,
            Function.update (Function.update w.2 p (b * w.2 p)) p 0) :
              (Fin r → ℝ) × (Fin n → ℝ)) = w - w.2 p • (0, Pi.single p 1) := by
        refine Prod.ext (by simp) (funext fun i => ?_)
        by_cases hi : i = p
        · subst hi
          simp
        · simp [hi]
      rw [this]
      exact Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (hsingle hx))
    let e' : verticalSpace (bentSet (σ β) p τ₀) x ≃ₗ[ℝ]
        verticalSpace (σ β).M (bendSlicePoint p τ₀ x) :=
      { toFun := fun v => ⟨sliceVector v.1, hslice hx hx0 v.2⟩
        map_add' := fun v w => Subtype.ext (Prod.ext rfl (funext fun i => by
          by_cases hi : i = p
          · subst hi
            simp [sliceVector]
            ring
          · simp [sliceVector, hi]))
        map_smul' := fun a v => Subtype.ext (Prod.ext rfl (funext fun i => by
          by_cases hi : i = p
          · subst hi
            simp [sliceVector]
            ring
          · simp [sliceVector, hi]))
        invFun := fun w => ⟨_, hinvFun w.1 w.2⟩
        left_inv := fun v => by
          have hv := ((hvert hx hx0 v.1).1 v.2).1
          refine Subtype.ext (Prod.ext ?_ ?_)
          · funext i
            refine Fin.cases ?_ (fun i => ?_) i
            · simp only [sliceVector, Fin.cons_zero, Function.update_self]
              rw [← hv]
              ring
            · simp [sliceVector]
          · simp only [sliceVector, Function.update_self, Function.update_idem]
            exact Function.update_eq_self_iff.2 hv.symm
        right_inv := fun w => by
          refine Subtype.ext (Prod.ext (by simp [sliceVector]) ?_)
          simp [sliceVector] }
    refine ⟨a, e'.trans e, fun q hq => ?_⟩
    exact he (φ q) (congrArg (bendSlicePoint p τ₀) hq)
  · -- the graph
    show bendGraph p (G β) = _
    rw [hGF]
    ext z
    constructor
    · rintro ⟨s, ⟨hs0, hs1⟩, zE, hzE, rfl⟩
      rw [← hGF] at hzE
      have hmove := hinv β zE hzE τ₀ hbox
      rw [← bendPoint_moveTime p s τ₀ zE]
      rw [hGF] at hmove
      obtain ⟨q, hq⟩ := hmove
      rw [← hq]
      have hqp : q.1.1.2.1 p = τ₀ := by
        have := congrArg (fun y => y.1.1.2.1 p) hq
        exact this.trans (Function.update_self _ _ _)
      let x : Total (r + 1) n 0 := ((Fin.cons (coneRadial s) q.1.1.1 : Fin (r + 1) → ℝ),
        Function.update q.1.1.2.1 p (1 / 2 + coneRise s), q.1.1.2.2)
      have hPx : bendSlicePoint p τ₀ x = q.1.1 := by
        refine Prod.ext (funext fun i => by simp [bendSlicePoint, x]) (Prod.ext ?_ rfl)
        simp only [bendSlicePoint, x, Function.update_idem]
        exact Function.update_eq_self_iff.2 hqp.symm
      have hu : coneRadial s + (1 / 2 + coneRise s) - 1 / 2 = s := by
        rw [coneRadial]
        ring
      have hrise := coneRise_nonneg hs0
      have hrise' := (coneRise_lt_half_iff hs0).2 hs1
      have hx : x ∈ bentSet (σ β) p τ₀ := by
        refine ⟨hPx ▸ q.2.1.1, ?_, ?_⟩
        · simp only [x, Function.update_self]
          exact ⟨by linarith, by linarith⟩
        · simp only [x, Fin.cons_zero, Function.update_self,
            abs_of_nonneg (coneRadial_nonneg_iff.2 hs0), hu]
          ring
      have hx0 : 0 ≤ x.1 0 := by
        simpa [x] using coneRadial_nonneg_iff.2 hs0
      let v : (Fin (r + 1) → ℝ) × (Fin n → ℝ) :=
        ((Fin.cons ((1 - deriv coneRise s) * q.1.2.2 p) q.1.2.1 : Fin (r + 1) → ℝ),
          Function.update q.1.2.2 p (deriv coneRise s * q.1.2.2 p))
      have hv : v ∈ verticalSpace (bentSet (σ β) p τ₀) x := by
        refine (hvert hx hx0 v).2 ⟨?_, ?_⟩
        · simp only [x, v, Fin.cons_zero, Function.update_self, hu]
          ring
        · rw [hPx]
          have : ((fun i => v.1 i.succ, Function.update v.2 p 0) :
              (Fin r → ℝ) × (Fin n → ℝ)) = q.1.2 - q.1.2.2 p • (0, Pi.single p 1) := by
            refine Prod.ext (by simp [v]) (funext fun i => ?_)
            by_cases hi : i = p
            · subst hi
              simp [v]
            · simp [v, hi]
          rw [this]
          exact Submodule.sub_mem _ q.2.1.2 (Submodule.smul_mem _ _ (hPx ▸ hsingle hx))
      have hcorner : (x, v) ∈ cornerBundle (bentSet (σ β) p τ₀) (c + 1) :=
        ⟨⟨hx, hv⟩, fun i => Fin.cases (fun _ => hx0)
          (fun i hi => by simpa [x] using q.2.2 i (by simpa using hi)) i⟩
      refine ⟨⟨(x, v), hcorner⟩, ?_⟩
      have hφq : φ ⟨(x, v), hcorner⟩ = q := by
        refine Subtype.ext (Prod.ext hPx
          (Prod.ext (funext fun i => by simp [φ, sliceVector, v]) ?_))
        simp only [φ, sliceVector, v, Fin.cons_zero, Function.update_self, Function.update_idem]
        exact Function.update_eq_self_iff.2 (by ring)
      refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) ?_
      · show extendZero (r + 1) x.1 = shiftInf _ (extendZero r q.1.1.1)
        rw [extendZero_eq_shiftInf x.1 (show x.1 0 = coneRadial s by simp [x])]
        simp [x]
      · show extendZero (r + 1) v.1 = shiftInf _ (extendZero r q.1.2.1)
        rw [extendZero_eq_shiftInf v.1
          (show v.1 0 = (1 - deriv coneRise s) * q.1.2.2 p by simp [v])]
        simp [v]
      · exact congrArg F hφq
    · rintro ⟨q, rfl⟩
      have hx := q.2.1.1
      have hx0 := hone q
      obtain ⟨hu0, hu⟩ := bentSet_param (σ β) p τ₀ hx
      have hx3 := hx.2.2
      rw [abs_of_nonneg hx0] at hu0 hu hx3
      have hu1 : q.1.1.1 0 + q.1.1.2.1 p - 1 / 2 < 3 / 2 := by
        refine (coneRise_lt_half_iff hu0).1 ?_
        rw [hx3]
        linarith [hx.2.1.2]
      refine ⟨_, ⟨hu0, hu1⟩,
        (((φ q).1.1.toInf, (extendZero r (φ q).1.2.1, (φ q).1.2.2)), F (φ q)), ⟨φ q, rfl⟩, ?_⟩
      have hv := ((hvert hx hx0 q.1.2).1 q.2.1.2).1
      refine Prod.ext (Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_)) rfl
      · exact (extendZero_eq_shiftInf q.1.1.1 hu.symm).trans rfl
      · show q.1.1.2.1 = Function.update (Function.update q.1.1.2.1 p τ₀) p _
        rw [Function.update_idem, hx3]
        exact (Function.update_eq_self_iff.2 (by ring)).symm
      · show extendZero (r + 1) q.1.2.1 = shiftInf _ _
        refine (extendZero_eq_shiftInf q.1.2.1 ?_).trans rfl
        show q.1.2.1 0 = (1 - _) * Function.update q.1.2.2 p _ p
        rw [Function.update_self, sub_mul, one_mul, ← hv]
        ring
      · show q.1.2.2 = Function.update (Function.update q.1.2.2 p _) p
          (_ * Function.update q.1.2.2 p _ p)
        rw [Function.update_idem, Function.update_self]
        exact (Function.update_eq_self_iff.2 hv.symm).symm

end CobordismSingularities
