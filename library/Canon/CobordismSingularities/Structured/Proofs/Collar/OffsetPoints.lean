import Canon.CobordismSingularities.Collar.Proofs.ConfigProduct.Collar
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedReps
import Canon.CobordismSingularities.Structured.Proofs.Collar.Offsets
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkData
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.StandardSequences

/-!
# Points of the doubles and the doubles of their links

Over a folded point of a class configuration there is one class of a frame and, near the deepest
stratum, every point of that stratum carries the point next to it with the frame and the radial
vector.  The doubles of the strata of the link at that class are, in `ℝ^M`, symmetric manifolds
whose tangent vectors with components along the box are the spans of the vectors of the link.

## Main results

* `CobordismSingularities.Collar.IsClassConfig.pointClasses_eq`: one class over each point.
* `CobordismSingularities.Collar.IsClassConfigPart.exists_coneLift`: the points over the cones.
* `CobordismSingularities.Collar.mem_span_vec_iff`: the spans of the vectors of the links.
-/

open Set Filter Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (placePoint fold)
open CobordismSingularities.Structured.Excision (ConfigShape IsLinkData)
open CobordismSingularities.StrataSmoothing (padTo radialIndex exists_radialCoord_eq radialCoord_lt)
open HigherBord (extendZero extendZero_injective)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

/-! ### Maps equal on a set -/

/-- Maps which are equal on a set near a point have equal derivatives on its tangent vectors
there. -/
theorem fderiv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {S : Set E} {e : E}
    (hf : DifferentiableAt ℝ f e) (hg : DifferentiableAt ℝ g e) (he : f e = g e)
    (h : f =ᶠ[𝓝[S] e] g) {v : E} (hv : v ∈ Submodule.span ℝ (tangentConeAt ℝ S e)) :
    fderiv ℝ f e v = fderiv ℝ g e v := by
  have h1 := (hf.hasFDerivAt.hasFDerivWithinAt (s := S)).unique_on
    ((hg.hasFDerivAt.hasFDerivWithinAt (s := S)).congr_of_eventuallyEq h he)
  exact LinearMap.eqOn_span (f := (fderiv ℝ f e).toLinearMap) (g := (fderiv ℝ g e).toLinearMap)
    h1 hv

/-! ### Signs of coordinates -/

/-- The folded extension of a vector. -/
theorem fold_extendZero (c R : ℕ) (y : Fin R → ℝ) :
    fold c (extendZero R y) = extendZero R fun p ↦ if (p : ℕ) < c then |y p| else y p := by
  funext p
  rcases lt_or_ge p R with h | h
  · simp [fold, extendZero, h]
  · simp [fold, extendZero, h.not_gt]

/-- A property kept by the changes of signs of the first `c` coordinates depends only on the
folded vector. -/
theorem induction_sign {R c : ℕ} {P : (Fin R → ℝ) → Prop}
    (step : ∀ y, P y → ∀ p : Fin R, (p : ℕ) < c → P (Function.update y p (-y p)))
    {y y' : Fin R → ℝ} (hy : P y) (h : fold c (extendZero R y') = fold c (extendZero R y)) :
    P y' := by
  classical
  rw [fold_extendZero, fold_extendZero] at h
  have hp := congrFun (extendZero_injective R h)
  suffices key : ∀ T : Finset (Fin R), P fun p ↦ if p ∈ T then y' p else y p by
    simpa using key Finset.univ
  intro T
  induction T using Finset.induction_on with
  | empty => simpa using hy
  | insert b T hb ih =>
    by_cases e : y' b = y b
    · convert ih using 2 with p
      by_cases hpb : p = b
      · subst hpb
        simp [hb, e]
      · simp [hpb]
    · have hbc : (b : ℕ) < c ∧ y' b = -y b := by
        have := hp b
        split_ifs at this with hc
        · exact ⟨hc, (abs_eq_abs.1 this).resolve_left e⟩
        · exact absurd this e
      convert step _ ih b hbc.1 using 1
      funext p
      by_cases hpb : p = b
      · subst hpb
        simp [hb, hbc.2]
      · simp [hpb]

/-- A reflection changes the sign of one entry. -/
theorem linkStrataCoords_flip {k N : ℕ} (h : k ≤ N) (i : Fin k) (e : Fin N → ℝ) :
    (linkStrataCoords h).flip i e =
      Function.update e (radialIndex h i) (-e (radialIndex h i)) := by
  funext p
  rw [StrataSmoothing.StrataCoords.flip_apply, StrataSmoothing.standardCoords_radial]
  show e p - (2 * e (radialIndex h i)) • (Pi.single (radialIndex h i) (1 : ℝ) : Fin N → ℝ) p = _
  by_cases hp : p = radialIndex h i
  · subst hp
    simp
    ring
  · simp [hp]

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}

/-! ### Points and classes -/

/-- A point with a radial coordinate that is not negative is folded. -/
theorem foldOne_of_nonneg {l : SimplexCategory} {x : Point n l.len} (h : 0 ≤ x.1.1 0) :
    foldOne x = x := by
  refine Prod.ext (Prod.ext (funext fun q ↦ ?_) rfl) rfl
  show (if q < 1 then |x.1.1 q| else x.1.1 q) = _
  split_ifs with hq
  · rw [Nat.lt_one_iff.1 hq, abs_of_nonneg h]
  · rfl

/-- **The representatives over one point differ by rotations.** -/
theorem IsClassConfig.exists_pointRotate_eq (hσ : IsClassConfig σ) {β β' : Fin m} {j : ℕ}
    (hj : j ≤ n) {x : Point n a.len} {v v' : Excision.ConfigValue (pointShape n k)}
    {u u' : X.Frame (Fin.last k).succ} (hS : (x, (v, u)) ∈ liftStrata σ β)
    (hS' : (x, (v', u')) ∈ liftStrata σ β') (hc : Excision.codim v = j)
    (hc' : Excision.codim v' = j) :
    β = β' ∧ ∃ g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ,
      pointRotate g v = v' ∧ g • u = u' := by
  obtain ⟨hw, hv⟩ := (hσ β).exists_place_of_mem_liftStrata hj hS hc
  obtain ⟨hw', hv'⟩ := (hσ β').exists_place_of_mem_liftStrata hj hS' hc'
  refine ⟨?_, classMk_eq_classMk_iff.1 (hv.symm.trans hv')⟩
  by_contra hne
  exact Set.disjoint_left.1 (σ.family.disjoint hne) hw hw'

/-- The folded points of codimension `k` lie in the doubles. -/
theorem IsClassConfigPart.mem_doubleOn {β : Fin m} (hk : k < n) (h : IsClassConfigPart σ β)
    {z : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ liftStrata σ β) (hc : Excision.codim z.2.1 = k) :
    z.1 ∈ doubleOn σ univ ∧ foldOne z.1 = z.1 :=
  ⟨⟨trivial, β, (h.mem_classDouble_of_mem_liftStrata hk.le hz hc).1⟩,
    foldOne_of_nonneg ((h.mem_classDouble_of_mem_liftStrata hk.le hz hc).2 0 (by omega))⟩

/-- **One class over each point.** -/
theorem IsClassConfig.pointClasses_eq (hk : k < n) (hσ : IsClassConfig σ) {β : Fin m}
    {x : Point n a.len} {v : Excision.ConfigValue (pointShape n k)}
    {u : X.Frame (Fin.last k).succ} (hS : (foldOne x, (v, u)) ∈ liftStrata σ β)
    (hc : Excision.codim v = k) : pointClasses σ x = {Quotient.mk _ u} := by
  ext b
  refine ⟨?_, fun hb ↦ ⟨β, _, hS, hc, rfl, hb.symm⟩⟩
  rintro ⟨β', ⟨y, v', u'⟩, hS', hc', hy : y = foldOne x, rfl⟩
  subst hy
  obtain ⟨-, g, -, hg⟩ := hσ.exists_pointRotate_eq hk.le hS hS' hc hc'
  exact Quotient.sound ⟨g, hg⟩

/-- A point of the deepest stratum has zero radial coordinate. -/
theorem IsClassConfigPart.apply_zero_of_codim {β : Fin m} (hk : k < n)
    (h : IsClassConfigPart σ β)
    {z : Point n a.len × (Excision.ConfigValue (pointShape n k) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ liftStrata σ β) (hc : Excision.codim z.2.1 = k + 1) : z.1.1.1 0 = 0 :=
  h.classDouble_support (h.mem_classDouble_of_mem_liftStrata (by omega) hz hc).1
    fun h' ↦ h'.elim (fun h ↦ by omega) fun h ↦ by omega

/-- **Points over the cones.** Near the deepest stratum, moved out along the radial coordinate,
its points carry points of codimension `k` with the frame and the radial vector. -/
theorem IsClassConfigPart.exists_coneLift {β : Fin m} (hk : k < n) (h : IsClassConfigPart σ β)
    {q₀ : (Fin n → ℝ) × Canon.TopologicalSimplex a.len} (hq : q₀ ∈ σ.family.intervals.box) :
    ∃ O, IsOpen O ∧ q₀ ∈ O ∧ ∃ c : ℝ, 0 < c ∧ ∀ zS ∈ liftStrata σ β,
      Excision.codim zS.2.1 = k + 1 → timeParam zS.1 ∈ O → ∀ r : ℝ, 0 ≤ r → r < c →
        ∃ v : Excision.ConfigValue (pointShape n k),
          ((((Pi.single 0 r + zS.1.1.1, zS.1.1.2), zS.1.2) : Point n a.len), (v, zS.2.2)) ∈
            liftStrata σ β ∧ Excision.codim v = k ∧ v.2 = coneFrame k zS.2.1.2 := by
  obtain ⟨O, hO, hmem, c, hc, hiff⟩ := h.collar (Fin.last k) q₀ hq
  refine ⟨O, hO, hmem, c, hc, fun zS hS hcS hzO r hr hrc ↦ ?_⟩
  let v : Excision.ConfigValue (pointShape n k) :=
    (WithTopology.toTopology ⊥ ⟨(Fin.last k).castSucc, ⟨le_rfl⟩⟩, coneFrame k zS.2.1.2)
  refine ⟨v, (hiff ((((Pi.single 0 r + zS.1.1.1, zS.1.1.2), zS.1.2) : Point n a.len),
    (v, zS.2.2)) hzO le_rfl ?_).2 ((mem_coneSet_pointShape_iff hk).2
      ⟨rfl, (zS.1, zS.2.1), hS, hcS, r, hr, rfl, rfl⟩), rfl, rfl⟩
  rw [show radialCoord (k + 1) (Fin.last k) = 0 from Nat.sub_self _]
  simpa [h.apply_zero_of_codim hk hS hcS] using hrc

/-- Every moved point comes from a point of codimension `k` with the same frame. -/
theorem IsClassConfigPart.exists_lift_of_movedLift {β : Fin m} (hk : k < n)
    (h : IsClassConfigPart σ β) {c : ℕ}
    {z : Point n a.len × ((Fin n → Ambient n) × X.Frame (Fin.last k).succ)}
    (hz : z ∈ movedLift σ β c) :
    ∃ (x : Point n a.len) (v : Excision.ConfigValue (pointShape n k)),
      (x, (v, z.2.2)) ∈ liftStrata σ β ∧ Excision.codim v = k ∧
        z.1 = ((collarMove k x.1.1, x.1.2), x.2) := by
  obtain ⟨zS, hS, hc, h₁, h₂⟩ := hz
  rw [show z.2.2 = zS.2.2 from congrArg Prod.snd h₂]
  rcases codim_pointShape zS.2.1 with hk' | hk'
  · exact ⟨zS.1, zS.2.1, hS, hk', h₁⟩
  · obtain ⟨O, -, hO, c, hc', hcone⟩ := h.exists_coneLift hk
      ((h.isBordismFamilyOfDim_classDouble (show k + 1 ≤ n by omega)).mem_box zS.1
        (h.mem_classDouble_of_mem_liftStrata (by omega) hS hk').1)
    obtain ⟨v, hv, hvk, -⟩ := hcone zS hS hk' hO 0 le_rfl hc'
    refine ⟨zS.1, v, ?_, hvk, h₁⟩
    rwa [Pi.single_zero, zero_add] at hv

/-! ### The doubles of the links over a point -/

/-- The double of a stratum of the link at a class, read at one of its frames. -/
theorem mem_linkDoubleSet_mk {u : X.Frame (Fin.last k).succ} {j : Fin (k + 1)} {e : ℕ → ℝ} :
    e ∈ linkDoubleSet X j (Quotient.mk _ u) ↔
      ∃ r, (fold (k - j) e, r) ∈ X.link (Fin.last k) u j := by
  refine ⟨?_, fun ⟨r, hr⟩ ↦ ⟨u, rfl, r, hr⟩⟩
  rintro ⟨f, hf, r, hr⟩
  obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.1 (Quotient.exact hf.symm)
  exact ⟨_, X.mem_link_smul (Fin.last k) f j g _ r hr⟩

/-- The points of the doubles use the coordinates of their strata. -/
theorem HasBandedLinks.apply_eq_zero (hB : HasBandedLinks X) {j : Fin (k + 1)} {b : FrameClass X}
    {e : ℕ → ℝ} (he : e ∈ linkDoubleSet X j b) {q : ℕ} (hq : q ∉ stratumCoords k (j : ℕ)) :
    e q = 0 := by
  obtain ⟨M, hM, hzero, hbanded⟩ := hB.banded {b} isCompact_singleton
  obtain ⟨ε, hε⟩ := hbanded (Fin 0 → ℝ) univ (fun _ ↦ b) isOpen_univ continuousOn_const
    fun _ _ ↦ rfl
  rcases lt_or_ge q M with hqM | hqM
  · let e' : Fin M → ℝ := fun p ↦ e p
    have hext : extendZero M e' = e := by
      funext p
      rcases lt_or_ge p M with hp | hp
      · simp [extendZero, hp, e']
      · simp [extendZero, hp.not_gt, hzero b rfl j e he p hp]
    have := hε.support j (e', 0) ⟨trivial, by rw [hext]; exact he⟩
    have h0 := StrataSmoothing.extendZero_eq_zero_of_proj_eq_self hM (fun _ h ↦ h.elim) j this
      (p := q) fun h ↦ hq h.1
    rwa [hext] at h0
  · exact hzero b rfl j e he q hqM

variable {x : Point n a.len} {u : X.Frame (Fin.last k).succ} {M : ℕ} {j : Fin (k + 1)}
  {e : Fin M → ℝ} (hu : pointClasses σ x = {Quotient.mk _ u})

include hu

/-- The double in `ℝ^M` of the link over a point, at one of its frames. -/
theorem mem_pointLink_iff :
    e ∈ pointLink σ j M x ↔ ∃ r, (fold (k - j) (extendZero M e), r) ∈ X.link (Fin.last k) u j := by
  rw [← mem_linkDoubleSet_mk]
  show (∃ b ∈ pointClasses σ x, _) ↔ _
  simp [hu]

/-- The doubles are symmetric. -/
theorem mem_pointLink_of_fold_eq {e' : Fin M → ℝ} (he : e ∈ pointLink σ j M x)
    (h : fold (k - j) (extendZero M e') = fold (k - j) (extendZero M e)) :
    e' ∈ pointLink σ j M x := by
  rw [mem_pointLink_iff hu] at he ⊢
  rwa [h]

/-- The doubles are kept by the reflections. -/
theorem flip_mem_pointLink (hM : k ≤ M) {i : Fin k} (hji : j ≤ i.castSucc)
    (he : e ∈ pointLink σ j M x) : (linkStrataCoords hM).flip i e ∈ pointLink σ j M x := by
  refine mem_pointLink_of_fold_eq hu he (funext fun p ↦ ?_)
  rw [StrataSmoothing.extendZero_flip hM]
  by_cases hp : p = radialCoord k i
  · subst hp
    simp [fold, radialCoord_lt hji]
  · simp [fold, hp]

/-- A point of the orthant of the double is a point of the link. -/
theorem exists_link_of_nonneg (hM : k ≤ M) (he : e ∈ pointLink σ j M x)
    (hpos : ∀ i : Fin k, j ≤ i.castSucc → 0 ≤ (linkStrataCoords hM).radial i e) :
    ∃ r, (extendZero M e, r) ∈ X.link (Fin.last k) u j := by
  obtain ⟨r, hr⟩ := (mem_pointLink_iff hu).1 he
  refine ⟨r, ?_⟩
  rwa [show fold (k - j) (extendZero M e) = extendZero M e from funext fun p ↦ ?_] at hr
  simp only [fold]
  split_ifs with hp
  · obtain ⟨i, hji, rfl⟩ := exists_radialCoord_eq hp
    rw [StrataSmoothing.extendZero_radialCoord hM]
    exact abs_of_nonneg (by simpa [StrataSmoothing.standardCoords_radial] using hpos i hji)
  · rfl

variable (hlinks : ∀ b ∈ pointClasses σ x, ∀ j, ∀ e ∈ linkDoubleSet X j b, ∀ q, M ≤ q → e q = 0)

include hlinks

/-- A point of a link is one of the orthant of the double. -/
theorem exists_eq_extendZero_of_link (hX : IsLinkData X) (hM : k ≤ M) {e' : ℕ → ℝ}
    {r : Structured.Excision.StratumRep X (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))}
    (hr : (e', r) ∈ X.link (Fin.last k) u j) :
    ∃ e : Fin M → ℝ, e' = extendZero M e ∧ e ∈ pointLink σ j M x ∧
      ∀ i : Fin k, j ≤ i.castSucc → 0 ≤ (linkStrataCoords hM).radial i e := by
  have hfold : fold (k - j) e' = e' := funext fun p ↦ by
    simp only [fold]
    split_ifs with hp
    · exact abs_of_nonneg (hX.nonneg hr hp)
    · rfl
  have hmem : e' ∈ linkDoubleSet X j (Quotient.mk _ u) :=
    mem_linkDoubleSet_mk.2 ⟨r, by rwa [hfold]⟩
  have he : e' = extendZero M fun p : Fin M ↦ e' p := funext fun p ↦ by
    rcases lt_or_ge p M with hp | hp
    · simp [extendZero, hp]
    · simp [extendZero, hp.not_gt, hlinks _ (by rw [hu]; rfl) j e' hmem p hp]
  refine ⟨_, he, (mem_pointLink_iff hu).2 ⟨r, by rwa [← he, hfold]⟩, fun i hji ↦ ?_⟩
  rw [StrataSmoothing.standardCoords_radial]
  exact hX.nonneg hr (radialCoord_lt hji)

/-- **The vectors of a link** span the tangent vectors of its double with the components along
the box. -/
theorem mem_span_vec_iff (hX : IsLinkData X)
    {r : Structured.Excision.StratumRep X (j.castLE (Nat.succ_le_succ (Fin.last k).isLt.le))}
    (hr : (extendZero M e, r) ∈ X.link (Fin.last k) u j) {U : Ambient n} :
    U ∈ Submodule.span ℝ (range r.vec) ↔
      ∃ U' ∈ Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M x) e),
        U.1 = extendZero M U' ∧ ∀ d : Fin n, (d : ℕ) < k → U.2 d = 0 := by
  obtain ⟨R, D, hD⟩ := hX.exists_double (Fin.last k) u j
  obtain ⟨y, hy, -, he⟩ := (hD.exists_link_iff _).1 ⟨r, hr⟩
  have hsymm : ∀ y' ∈ D, ∀ y'' : Fin R → ℝ,
      fold (k - j) (extendZero R y'') = fold (k - j) (extendZero R y') → y'' ∈ D :=
    fun y' hy' y'' h ↦ induction_sign (P := (· ∈ D))
      (fun z hz p hp ↦ hD.symmetric z hz p hp) hy' h
  have hmem : ∀ y' ∈ D, extendZero R y' ∈ linkDoubleSet X j (Quotient.mk _ u) := fun y' hy' ↦ by
    rw [mem_linkDoubleSet_mk, fold_extendZero]
    refine (hD.exists_link_iff _).2 ⟨_, hsymm y' hy' _ (funext fun p ↦ ?_), fun p hp ↦ ?_, rfl⟩
    · rw [← fold_extendZero]
      simp only [fold]
      split_ifs <;> simp
    · rw [if_pos (show (p : ℕ) < k - j from hp)]
      exact abs_nonneg _
  have hA : ∀ y' ∈ D, extendZero M (padTo R M y') = extendZero R y' := fun y' hy' ↦
    StrataSmoothing.extendZero_padTo fun p hp ↦
      hlinks _ (by rw [hu]; rfl) j _ (hmem y' hy') p hp
  have hBA : ∀ y' ∈ D, padTo M R (padTo R M y') = y' := fun y' hy' ↦ funext fun p ↦ by
    rw [StrataSmoothing.padTo_apply, hA y' hy']
    simp [extendZero]
  have himage : pointLink σ j M x = padTo R M '' D := by
    refine subset_antisymm (fun e' he' ↦ ?_) (image_subset_iff.2 fun y' hy' ↦ ?_)
    · obtain ⟨r', hr'⟩ := (mem_pointLink_iff hu).1 he'
      obtain ⟨y', hy', -, hy''⟩ := (hD.exists_link_iff _).1 ⟨r', hr'⟩
      have hzero : ∀ p, R ≤ p → extendZero M e' p = 0 := fun p hp ↦ by
        have := congrFun hy'' p
        rw [show extendZero R y' p = 0 from dif_neg hp.not_gt] at this
        simp only [fold] at this
        split_ifs at this
        · exact abs_eq_zero.1 this.symm
        · exact this.symm
      have hext : extendZero R (padTo M R e') = extendZero M e' :=
        StrataSmoothing.extendZero_padTo hzero
      have hin : padTo M R e' ∈ D := hsymm y' hy' _ (by
        rw [hext, hy'']
        funext p
        simp only [fold]
        split_ifs <;> simp)
      exact ⟨_, hin, extendZero_injective M ((hA _ hin).trans hext)⟩
    · refine ⟨_, by rw [hu]; rfl, ?_⟩
      rw [hA y' hy']
      exact hmem y' hy'
  obtain rfl : padTo R M y = e := extendZero_injective M ((hA y hy).trans he)
  rw [hD.mem_span_iff _ r hr y hy he, himage,
    span_tangentConeAt_image_of_leftInvOn (padTo R M) (padTo M R) hBA hy]
  have htan : ∀ w ∈ Submodule.span ℝ (tangentConeAt ℝ D y),
      extendZero M (padTo R M w) = extendZero R w := fun w hw ↦ by
    have hfix : padTo M R (padTo R M w) = w := by
      have := fderiv_eq_of_eventuallyEq (f := (padTo M R).comp (padTo R M)) (g := id)
        (ContinuousLinearMap.differentiableAt _) differentiableAt_id (hBA y hy)
        (eventuallyEq_nhdsWithin_of_eqOn hBA) hw
      rw [ContinuousLinearMap.fderiv, fderiv_id] at this
      exact this
    refine StrataSmoothing.extendZero_padTo fun p hp ↦ ?_
    rw [← hfix]
    rcases lt_or_ge p R with hpR | hpR
    · simp [extendZero, hpR, StrataSmoothing.padTo_apply, hp.not_gt]
    · simp [extendZero, hpR.not_gt]
  constructor
  · rintro ⟨⟨w, hw, hw'⟩, hbox⟩
    exact ⟨_, ⟨w, hw, rfl⟩, hw'.trans (htan w hw).symm, hbox⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, hw', hbox⟩
    exact ⟨⟨w, hw, hw'.trans (htan w hw)⟩, hbox⟩

omit hu hlinks in
/-- The points and tangent vectors of the doubles use the coordinates of their strata. -/
theorem proj_eq_self_of_mem_tangent (hB : HasBandedLinks X) (hM : k ≤ M) :
    (∀ e' ∈ pointLink σ j M x, (linkStrataCoords hM).proj j e' = e') ∧
      ∀ e' ∈ pointLink σ j M x, ∀ U ∈ Submodule.span ℝ (tangentConeAt ℝ (pointLink σ j M x) e'),
        (linkStrataCoords hM).proj j U = U := by
  have hfix : ∀ e' ∈ pointLink σ j M x, (linkStrataCoords hM).proj j e' = e' := by
    rintro e' ⟨b, -, he'⟩
    exact StrataSmoothing.proj_eq_self hM _ j fun p hp ↦
      hB.apply_eq_zero he' fun hp' ↦ hp ⟨hp', notMem_empty p⟩
  refine ⟨hfix, fun e' he' U hU ↦ ?_⟩
  have := fderiv_eq_of_eventuallyEq (f := (linkStrataCoords hM).proj j) (g := id)
    (ContinuousLinearMap.differentiableAt _) differentiableAt_id (hfix e' he')
    (eventuallyEq_nhdsWithin_of_eqOn hfix) hU
  rwa [ContinuousLinearMap.fderiv, fderiv_id] at this

end CobordismSingularities.Collar
