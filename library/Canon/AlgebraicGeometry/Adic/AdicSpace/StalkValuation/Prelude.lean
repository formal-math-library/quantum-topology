import Canon.AlgebraicGeometry.Adic.StructurePresheaf
import Canon.AlgebraicGeometry.Adic.Spectrum
import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.Topology.Sheaves.Stalks

noncomputable section

open CategoryTheory Opposite TopologicalSpace Topology

universe u

namespace StalkValuation

variable {A : Type u} [CommRing A] [TopologicalSpace A]

open Spa

/-- `t/s ∈ A(T/s)`. -/
def frac (p : RationalPresentation A) (t : A) : p.AwayRing :=
  IsLocalization.mk' (Localization.Away p.s) t
    (⟨p.s, Submonoid.mem_powers p.s⟩ : Submonoid.powers p.s)

/-- (H1) The infimum topology on `A(T/s)` satisfies the three conditions it is the infimum of. -/
def H_topology_mem (p : RationalPresentation A) : Prop :=
  (∀ U ∈ nhds (0 : p.AwayRing), ∃ G : AddSubgroup p.AwayRing,
      IsOpen (G : Set p.AwayRing) ∧ (G : Set p.AwayRing) ⊆ U) ∧
    Continuous (algebraMap A p.AwayRing) ∧ ∀ t ∈ p.T, IsPowerBounded (frac p t)

/-- (H2) A ring map out of `A(T/s)` to a nonarchimedean topological ring is continuous as soon
as it is continuous on `A` and sends each `t/s` to a power-bounded element. -/
def H_continuous_of_lift (p : RationalPresentation A) : Prop :=
  ∀ (B : Type u) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B],
    (∀ U ∈ nhds (0 : B), ∃ G : AddSubgroup B, IsOpen (G : Set B) ∧ (G : Set B) ⊆ U) →
    ∀ f : p.AwayRing →+* B, Continuous (f.comp (algebraMap A p.AwayRing)) →
      (∀ t ∈ p.T, IsPowerBounded (f (frac p t))) → Continuous f

/-- H2 holds: the topology pulled back along `f` lies in the family defining `A(T/s)`. -/
theorem H_continuous_of_lift_holds (p : RationalPresentation A) : H_continuous_of_lift p := by
  intro B _ tB _ hB f hfA hpb
  let τ : RingTopology (Localization.Away p.s) :=
    { toTopologicalSpace := tB.induced f
      toContinuousAdd := continuousAdd_induced f
      toContinuousMul := continuousMul_induced f
      toContinuousNeg := (topologicalAddGroup_induced f).toContinuousNeg }
  have hmem : τ ∈ {τ : RingTopology (Localization.Away p.s) |
      (∀ U ∈ @nhds _ τ.toTopologicalSpace 0, ∃ G : AddSubgroup (Localization.Away p.s),
        @IsOpen _ τ.toTopologicalSpace (G : Set (Localization.Away p.s)) ∧ (G : Set _) ⊆ U) ∧
      @Continuous _ _ _ τ.toTopologicalSpace (algebraMap A (Localization.Away p.s)) ∧
      ∀ t ∈ p.T, @IsPowerBounded _ _ τ.toTopologicalSpace
        (IsLocalization.mk' (Localization.Away p.s) t
          (⟨p.s, Submonoid.mem_powers p.s⟩ : Submonoid.powers p.s))} := by
    refine ⟨fun U hU => ?_, ?_, fun t ht => ?_⟩
    · change U ∈ @nhds _ (tB.induced f) 0 at hU
      rw [nhds_induced] at hU
      obtain ⟨V, hV, hVU⟩ := hU
      obtain ⟨G, hG, hGV⟩ := hB V (by simpa only [map_zero] using hV)
      exact ⟨G.comap f.toAddMonoidHom, isOpen_induced hG, fun x hx => hVU (hGV hx)⟩
    · exact continuous_induced_rng.2 hfA
    · intro U hU
      change U ∈ @nhds _ (tB.induced f) 0 at hU
      rw [nhds_induced] at hU
      obtain ⟨V, hV, hVU⟩ := hU
      obtain ⟨W, hW, hWV⟩ := hpb t ht V (by simpa only [map_zero] using hV)
      refine ⟨f ⁻¹' W, ?_, fun v hv s hs => hVU ?_⟩
      · change f ⁻¹' W ∈ @nhds _ (tB.induced f) 0
        rw [nhds_induced]
        exact Filter.preimage_mem_comap (by simpa only [map_zero] using hW)
      · obtain ⟨n, rfl⟩ := hs
        change f ((show p.AwayRing from v) * frac p t ^ n) ∈ V
        rw [map_mul, map_pow]
        exact hWV _ hv _ ⟨n, rfl⟩
  have hle := sInf_le hmem
  exact continuous_iff_le_induced.2 hle

/-- H1 holds: the infimum keeps each of the three conditions. -/
theorem H_topology_mem_holds (p : RationalPresentation A) : H_topology_mem p := by
  let S : Set (RingTopology (Localization.Away p.s)) := {τ |
    (∀ U ∈ @nhds _ τ.toTopologicalSpace 0, ∃ G : AddSubgroup (Localization.Away p.s),
      @IsOpen _ τ.toTopologicalSpace (G : Set (Localization.Away p.s)) ∧ (G : Set _) ⊆ U) ∧
    @Continuous _ _ _ τ.toTopologicalSpace (algebraMap A (Localization.Away p.s)) ∧
    ∀ t ∈ p.T, @IsPowerBounded _ _ τ.toTopologicalSpace
      (IsLocalization.mk' (Localization.Away p.s) t
        (⟨p.s, Submonoid.mem_powers p.s⟩ : Submonoid.powers p.s))}
  have htop : (inferInstance : TopologicalSpace p.AwayRing) =
      sInf (RingTopology.toTopologicalSpace '' S) := rfl
  have hle : ∀ τ ∈ S,
      (inferInstance : TopologicalSpace p.AwayRing) ≤ τ.toTopologicalSpace :=
    fun τ hτ => htop ▸ sInf_le ⟨τ, hτ, rfl⟩
  refine ⟨fun U hU => ?_, ?_, fun t ht => ?_⟩
  · let F : Filter p.AwayRing :=
      { sets := {U | ∃ G : AddSubgroup p.AwayRing,
          IsOpen (G : Set p.AwayRing) ∧ (G : Set p.AwayRing) ⊆ U}
        univ_sets := ⟨⊤, isOpen_univ, Set.subset_univ _⟩
        sets_of_superset := by
          rintro U V ⟨G, hG, h⟩ hUV
          exact ⟨G, hG, h.trans hUV⟩
        inter_sets := by
          rintro U V ⟨G, hG, h⟩ ⟨G', hG', h'⟩
          refine ⟨G ⊓ G', ?_, ?_⟩
          · rw [AddSubgroup.coe_inf]; exact hG.inter hG'
          · rw [AddSubgroup.coe_inf]; exact Set.inter_subset_inter h h' }
    have hF : F ≤ nhds (0 : p.AwayRing) := by
      change F ≤ @nhds _ (sInf (RingTopology.toTopologicalSpace '' S)) 0
      rw [nhds_sInf]
      refine le_iInf₂ fun t ht => ?_
      obtain ⟨τ, hτ, rfl⟩ := ht
      intro V hV
      obtain ⟨G, hG, hGV⟩ := hτ.1 V hV
      exact ⟨G, TopologicalSpace.le_def.1 (hle τ hτ) _ hG, hGV⟩
    exact hF hU
  · change @Continuous _ _ _ (sInf (RingTopology.toTopologicalSpace '' S)) _
    exact continuous_sInf_rng.2 fun t ht => by
      obtain ⟨τ, hτ, rfl⟩ := ht
      exact hτ.2.1
  · intro U hU
    let x := frac p t
    let F : Filter p.AwayRing :=
      { sets := {U | ∃ V ∈ nhds (0 : p.AwayRing),
          ∀ v ∈ V, ∀ y ∈ Set.range (x ^ · : ℕ → _), v * y ∈ U}
        univ_sets := ⟨Set.univ, Filter.univ_mem, fun _ _ _ _ => trivial⟩
        sets_of_superset := fun ⟨V, hV, h⟩ hUW => ⟨V, hV, fun v hv y hy => hUW (h v hv y hy)⟩
        inter_sets := fun ⟨V, hV, h⟩ ⟨V', hV', h'⟩ =>
          ⟨V ∩ V', Filter.inter_mem hV hV', fun v hv y hy => ⟨h v hv.1 y hy, h' v hv.2 y hy⟩⟩ }
    have hF : F ≤ nhds (0 : p.AwayRing) := by
      change F ≤ @nhds _ (sInf (RingTopology.toTopologicalSpace '' S)) 0
      rw [nhds_sInf]
      refine le_iInf₂ fun s hs => ?_
      obtain ⟨τ, hτ, rfl⟩ := hs
      intro W hW
      obtain ⟨V, hV, hVW⟩ := hτ.2.2 t ht W hW
      exact ⟨V, nhds_mono (hle τ hτ) hV, hVW⟩
    exact hF hU

/-- `p.s` is a unit in `A(r)` when `r.s = p.s * c`. -/
theorem isUnit_refine (p r : RationalPresentation A) (c : A) (hc : r.s = p.s * c) :
    IsUnit (algebraMap A r.AwayRing p.s) := by
  have hu : IsUnit (algebraMap A (Localization.Away r.s) r.s) :=
    IsLocalization.Away.algebraMap_isUnit r.s
  have he : algebraMap A (Localization.Away r.s) r.s =
      algebraMap A (Localization.Away r.s) p.s * algebraMap A (Localization.Away r.s) c := by
    rw [← map_mul]
    exact congrArg _ hc
  rw [he] at hu
  exact isUnit_of_mul_isUnit_left hu

/-- The algebraic map `A(p) → A(r)` for `r.s = p.s * c`. -/
def refineLift (p r : RationalPresentation A) (c : A) (hc : r.s = p.s * c) :
    p.AwayRing →+* r.AwayRing :=
  IsLocalization.Away.lift (S := Localization.Away p.s) p.s (isUnit_refine p r c hc)

/-- `refineLift` is a map of `A`-algebras. -/
theorem refineLift_comp (p r : RationalPresentation A) (c : A) (hc : r.s = p.s * c) :
    (refineLift p r c hc).comp (algebraMap A p.AwayRing) = algebraMap A r.AwayRing :=
  IsLocalization.Away.lift_comp (S := Localization.Away p.s) p.s (isUnit_refine p r c hc)

/-- (H5a) The localisation identity `t/s = tc/(sc)` in `A(r)`. -/
theorem refineLift_frac (p r : RationalPresentation A) (c : A) (hc : r.s = p.s * c) (t : A) :
    refineLift p r c hc (frac p t) = frac r (t * c) := by
  have hr : IsUnit (algebraMap A (Localization.Away r.s) r.s) :=
    IsLocalization.Away.algebraMap_isUnit r.s
  change IsLocalization.lift _ (IsLocalization.mk' (Localization.Away p.s) t
    (⟨p.s, Submonoid.mem_powers p.s⟩ : Submonoid.powers p.s)) = frac r (t * c)
  rw [IsLocalization.lift_mk'_spec]
  change algebraMap A (Localization.Away r.s) t =
    algebraMap A (Localization.Away r.s) p.s * IsLocalization.mk' (Localization.Away r.s) (t * c)
      (⟨r.s, Submonoid.mem_powers r.s⟩ : Submonoid.powers r.s)
  refine hr.mul_left_inj.1 ?_
  rw [mul_assoc, IsLocalization.mk'_spec, ← map_mul, ← map_mul]
  exact congrArg _ (by rw [hc]; ring)

/-- (H5) `A(p) → A(r)` is continuous (H1 for `r`, H2 for `p`, and H5a). -/
theorem refineLift_continuous (p r : RationalPresentation A) (c : A) (hc : r.s = p.s * c)
    (hT : ∀ t ∈ p.T, t * c ∈ r.T) : Continuous (refineLift p r c hc) := by
  obtain ⟨hna, hcont, hpb⟩ := H_topology_mem_holds r
  refine H_continuous_of_lift_holds p r.AwayRing hna _
    ((refineLift_comp p r c hc).symm ▸ hcont) fun t ht => ?_
  rw [refineLift_frac]
  exact hpb _ (hT t ht)

/-- `A⟨p⟩ → A⟨r⟩`, the completed refinement map. -/
def refineMap (p r : RationalPresentation A) (c : A) (hc : r.s = p.s * c)
    (hT : ∀ t ∈ p.T, t * c ∈ r.T) : p.CompletedRing →+* r.CompletedRing :=
  UniformSpace.Completion.extensionHom
    (UniformSpace.Completion.coeRingHom.comp (refineLift p r c hc))
    ((UniformSpace.Completion.continuous_coe _).comp (refineLift_continuous p r c hc hT))

/-- `refineMap` is continuous. -/
theorem refineMap_continuous (p r : RationalPresentation A) (c : A) (hc : r.s = p.s * c)
    (hT : ∀ t ∈ p.T, t * c ∈ r.T) : Continuous (refineMap p r c hc hT) :=
  UniformSpace.Completion.continuous_extension

/-- `refineMap` is a map over `A`. -/
theorem refineMap_comp (p r : RationalPresentation A) (c : A) (hc : r.s = p.s * c)
    (hT : ∀ t ∈ p.T, t * c ∈ r.T) :
    (refineMap p r c hc hT).comp p.toCompletedRing = r.toCompletedRing := by
  ext a
  change refineMap p r c hc hT ((algebraMap A p.AwayRing a : p.AwayRing) :
    p.CompletedRing) = ((algebraMap A r.AwayRing a : r.AwayRing) : r.CompletedRing)
  refine (UniformSpace.Completion.extensionHom_coe _ _ _).trans ?_
  exact congrArg (fun g : A →+* r.AwayRing => ((g a : r.AwayRing) : r.CompletedRing))
    (refineLift_comp p r c hc)

/-- `U(r) ⊆ U(p)` for a refinement (valuation algebra: cancel `|c(x)| ≠ 0`). -/
theorem rationalOpen_refine (P : HuberPair A) (p r : RationalPresentation A) (c : A)
    (hc : r.s = p.s * c) (hT : ∀ t ∈ p.T, t * c ∈ r.T) :
    rationalOpen P r.T r.s ⊆ rationalOpen P p.T p.s := by
  rintro x ⟨hrT, hrs⟩
  let _ := x.1
  let v := ValuativeRel.valuation A
  have hv : ∀ a b : A, x.1.vle a b ↔ v a ≤ v b := fun a b => Valuation.vle_iff_le v
  rw [hv, hc, map_mul, map_zero, le_zero_iff, mul_eq_zero, not_or] at hrs
  have hc0 : (0 : _) < v c := pos_iff_ne_zero.2 hrs.2
  refine ⟨fun t ht => ?_, ?_⟩
  · have h := (hv _ _).1 (hrT _ (hT t ht))
    rw [hc, map_mul, map_mul] at h
    exact (hv _ _).2 (le_of_mul_le_mul_right h hc0)
  · rw [hv, map_zero, le_zero_iff]
    exact hrs.1

/-- SECTION COMPATIBILITY along a refinement (the falsifier of the meet road): the sections'
clause applies to `refineMap`, so `φ(f_p) = f_r`. -/
theorem section_refine (P : HuberPair A) {W : Set (Spa P)} (f : structureSections P W)
    (p r : {p : RationalPresentation A // rationalOpen P p.T p.s ⊆ W}) (c : A)
    (hc : r.1.s = p.1.s * c) (hT : ∀ t ∈ p.1.T, t * c ∈ r.1.T) :
    refineMap p.1 r.1 c hc hT (f.1 p) = f.1 r :=
  f.2 p r (rationalOpen_refine P p.1 r.1 c hc hT) _ (refineMap_continuous p.1 r.1 c hc hT)
    (refineMap_comp p.1 r.1 c hc hT)

/-- The numerators of `p ∧ q`: the products `t t'`, `t ∈ T ∪ {s}`, `t' ∈ T' ∪ {s'}`. -/
def meetT [DecidableEq A] (p q : RationalPresentation A) : Finset A :=
  ((insert p.s p.T) ×ˢ (insert q.s q.T)).image fun ab => ab.1 * ab.2

/-- The presentation `p ∧ q`, given that `(T ∧ T') A` is open (H3). -/
def meet [DecidableEq A] (p q : RationalPresentation A)
    (h : IsOpen (Ideal.span (meetT p q : Set A) : Set A)) : RationalPresentation A :=
  ⟨meetT p q, p.s * q.s, h⟩

/-- (H3) `(T ∧ T') A` is open (proved in `MeetOpen.lean`). -/
def H_meet_isOpen [DecidableEq A] (_P : HuberPair A) (p q : RationalPresentation A) : Prop :=
  IsOpen (Ideal.span (meetT p q : Set A) : Set A)

/-- An ideal of `A` containing the image of an open ideal of an open subring is open. -/
theorem isOpen_of_map_le [IsTopologicalRing A] {A₀ : Subring A} (hA₀ : IsOpen (A₀ : Set A))
    {K : Ideal A₀} (hK : IsOpen (K : Set A₀)) {J : Ideal A} (h : K.map A₀.subtype ≤ J) :
    IsOpen (J : Set A) := by
  have himg : IsOpen (((↑) : A₀ → A) '' (K : Set A₀)) := hA₀.isOpenMap_subtype_val _ hK
  have hsub : ((↑) : A₀ → A) '' (K : Set A₀) ⊆ (J : Set A) := by
    rintro _ ⟨y, hy, rfl⟩
    exact h (Ideal.mem_map_of_mem A₀.subtype hy)
  exact J.toAddSubgroup.isOpen_of_mem_nhds
    (Filter.mem_of_superset (himg.mem_nhds ⟨0, K.zero_mem, rfl⟩) hsub)

/-- The left factor: `t ∈ T ↦ t s' ∈ T ∧ T'`. -/
theorem meet_left_mem [DecidableEq A] (p q : RationalPresentation A)
    (h : IsOpen (Ideal.span (meetT p q : Set A) : Set A)) :
    ∀ t ∈ p.T, t * q.s ∈ (meet p q h).T := fun t ht =>
  Finset.mem_image.2 ⟨(t, q.s), Finset.mem_product.2
    ⟨Finset.mem_insert_of_mem ht, Finset.mem_insert_self _ _⟩, rfl⟩

/-- The right factor: `t' ∈ T' ↦ t' s = s t' ∈ T ∧ T'`. -/
theorem meet_right_mem [DecidableEq A] (p q : RationalPresentation A)
    (h : IsOpen (Ideal.span (meetT p q : Set A) : Set A)) :
    ∀ t ∈ q.T, t * p.s ∈ (meet p q h).T := fun t ht =>
  Finset.mem_image.2 ⟨(p.s, t), Finset.mem_product.2
    ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ht⟩, mul_comm _ _⟩

/-- `(p ∧ q).s = p.s * q.s` (left). -/
theorem meet_s_left [DecidableEq A] (p q : RationalPresentation A)
    (h : IsOpen (Ideal.span (meetT p q : Set A) : Set A)) : (meet p q h).s = p.s * q.s :=
  rfl

/-- `(p ∧ q).s = q.s * p.s` (right). -/
theorem meet_s_right [DecidableEq A] (p q : RationalPresentation A)
    (h : IsOpen (Ideal.span (meetT p q : Set A) : Set A)) : (meet p q h).s = q.s * p.s :=
  mul_comm _ _

/-- (H4) `U(p ∧ q) = U(p) ∩ U(q)`. -/
theorem rationalOpen_meet [DecidableEq A] (P : HuberPair A) (p q : RationalPresentation A)
    (h : IsOpen (Ideal.span (meetT p q : Set A) : Set A)) :
    rationalOpen P (meet p q h).T (meet p q h).s =
      rationalOpen P p.T p.s ∩ rationalOpen P q.T q.s := by
  refine Set.Subset.antisymm (fun x hx =>
    ⟨rationalOpen_refine P p _ q.s (meet_s_left p q h) (meet_left_mem p q h) hx,
      rationalOpen_refine P q _ p.s (meet_s_right p q h) (meet_right_mem p q h) hx⟩) ?_
  rintro x ⟨⟨hT, hs⟩, hT', hs'⟩
  let _ := x.1
  let v := ValuativeRel.valuation A
  have hv : ∀ a b : A, x.1.vle a b ↔ v a ≤ v b := fun a b => Valuation.vle_iff_le v
  rw [hv, map_zero, le_zero_iff] at hs hs'
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    have ha' : v a ≤ v p.s := (Finset.mem_insert.1 ha).elim (fun e => e ▸ le_rfl)
      fun ha => (hv _ _).1 (hT a ha)
    have hb' : v b ≤ v q.s := (Finset.mem_insert.1 hb).elim (fun e => e ▸ le_rfl)
      fun hb => (hv _ _).1 (hT' b hb)
    rw [hv]
    change v (a * b) ≤ v (p.s * q.s)
    rw [map_mul, map_mul]
    exact mul_le_mul' ha' hb'
  · change ¬ x.1.vle (p.s * q.s) 0
    rw [hv, map_mul, map_zero, le_zero_iff, mul_eq_zero, not_or]
    exact ⟨hs, hs'⟩

variable {P : HuberPair A}

/-- `K_x`: the completion of `Frac(A / supp x)` for `|·|_x`. It is not
`Spa.completedResidueField`, whose non-analytic branch takes the trivial valuation and so forgets
`|·|_x`; the stalk valuation needs `|·|_x` itself. -/
abbrev K (x : Spa P) : Type u := x.residueValuation.Completion

/-- `A → K_x`. -/
def toK (x : Spa P) : A →+* K x :=
  UniformSpace.Completion.coeRingHom.comp <| (WithVal.equiv _).symm.toRingHom.comp <|
    (algebraMap (A ⧸ x.supp) (FractionRing (A ⧸ x.supp))).comp (Ideal.Quotient.mk x.supp)

/-- `A(T/s) → K_x`, for `s` a unit of `K_x`. -/
def psi (x : Spa P) (p : RationalPresentation A) (hs : IsUnit (toK x p.s)) :
    p.AwayRing →+* K x :=
  IsLocalization.Away.lift (S := Localization.Away p.s) p.s hs

/-- `psi` extends `toK`. -/
theorem psi_comp_algebraMap (x : Spa P) (p : RationalPresentation A) (hs : IsUnit (toK x p.s)) :
    (psi x p hs).comp (algebraMap A p.AwayRing) = toK x :=
  IsLocalization.Away.lift_comp (S := Localization.Away p.s) p.s hs

/-- `A⟨T/s⟩ → K_x`: the continuous extension of `x` to `A⟨T/s⟩`. -/
def psiHat (x : Spa P) (p : RationalPresentation A) (hs : IsUnit (toK x p.s))
    (hc : Continuous (psi x p hs)) : p.CompletedRing →+* K x :=
  UniformSpace.Completion.extensionHom (psi x p hs) hc

/-- The valuation `|·(x)|` on `K_x`. -/
def vK (x : Spa P) : Valuation (K x) (@ValuativeRel.ValueGroupWithZero A _ x.1) :=
  Valued.v

/-- The stalk `𝒪_{X,x}` of `Spa.presheafedSpace P`. -/
abbrev Stalk (x : Spa P) : CommRingCat.{u} :=
  TopCat.Presheaf.stalk (C := CommRingCat)
    (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) x

/-- The germ map `𝒪_X(W) → 𝒪_{X,x}`. -/
abbrev germ (W : Opens (TopCat.of (Spa P))) (x : Spa P) (hx : x ∈ W) :
    structureSections P W → Stalk x :=
  fun f => TopCat.Presheaf.germ (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat)
    W x hx f

/-- `|a(x)| ≤ |b(x)|` on the stalk: common representatives `f, g ∈ 𝒪_X(W)` and a rational
`x ∈ U(p) ⊆ W` with `|ψ̂_p(f_p)|_x ≤ |ψ̂_p(g_p)|_x`. A `Prop`: nothing is chosen. -/
def stalkRel (x : Spa P) (a b : Stalk x) : Prop :=
  ∃ (W : Opens (TopCat.of (Spa P))) (hx : x ∈ W) (f g : structureSections P W)
    (p : RationalPresentation A) (hpW : rationalOpen P p.T p.s ⊆ W)
    (_ : x ∈ rationalOpen P p.T p.s) (hs : IsUnit (toK x p.s)) (hψ : Continuous (psi x p hs)),
    germ W x hx f = a ∧ germ W x hx g = b ∧
      vK x (psiHat x p hs hψ (f.1 ⟨p, hpW⟩)) ≤ vK x (psiHat x p hs hψ (g.1 ⟨p, hpW⟩))

/-- (H6) Every open neighbourhood of `x` in `Spa(A, A⁺)` contains a rational one. -/
def H_basis (P : HuberPair A) : Prop :=
  ∀ (W : Set (Spa P)), IsOpen W → ∀ x ∈ W,
    ∃ p : RationalPresentation A, x ∈ rationalOpen P p.T p.s ∧ rationalOpen P p.T p.s ⊆ W

/-- (H7) `A → K_x` is continuous. -/
def H_toK_continuous (x : Spa P) : Prop := Continuous (toK x)

/-- (H8) For `x ∈ U(T/s)`, `s` maps to a unit of `K_x`. -/
def H_isUnit_s (x : Spa P) (p : RationalPresentation A) : Prop :=
  x ∈ rationalOpen P p.T p.s → IsUnit (toK x p.s)

/-- (H9) For `x ∈ U(T/s)`, `A(T/s) → K_x` is continuous (H2 with `|t/s|_x ≤ 1`). The hypothesis
`x ∈ U(T/s)` is needed: for `A = ℤ_p`, `T = {1}`, `s = p`, `A(1/p)` is `ℚ_p` with the
indiscrete topology and `ψ` to `K_x = ℚ_p` is not continuous. -/
def H_psi_continuous (x : Spa P) (p : RationalPresentation A) : Prop :=
  x ∈ rationalOpen P p.T p.s → ∀ hs : IsUnit (toK x p.s), Continuous (psi x p hs)

/-- (H9 as a step) H9 follows from H7. -/
def H9_step (P : HuberPair A) : Prop :=
  (∀ x : Spa P, H_toK_continuous x) → ∀ (x : Spa P) p, H_psi_continuous x p

/-- (H10, with its right twin: one statement for every refinement, so for both factors of a
meet) `ψ̂_r ∘ φ = ψ̂_p` on `A⟨p⟩` (density; `K_x` is Hausdorff). -/
def H_psiHat_refine (x : Spa P) (p r : RationalPresentation A) (c : A) (hc : r.s = p.s * c)
    (hT : ∀ t ∈ p.T, t * c ∈ r.T) : Prop :=
  ∀ (hs : IsUnit (toK x p.s)) (hs' : IsUnit (toK x r.s))
    (hψ : Continuous (psi x p hs)) (hψ' : Continuous (psi x r hs')),
    (psiHat x r hs' hψ').comp (refineMap p r c hc hT) = psiHat x p hs hψ

/-- (H11) Well-definedness on germs: any two representatives and rational charts at `x` give the
same value in `K_x`. -/
def H_germ_welldefined (x : Spa P) : Prop :=
  ∀ (W W' : Opens (TopCat.of (Spa P))) (hx : x ∈ W) (hx' : x ∈ W')
    (f : structureSections P W) (f' : structureSections P W')
    (p p' : RationalPresentation A) (hpW : rationalOpen P p.T p.s ⊆ W)
    (hpW' : rationalOpen P p'.T p'.s ⊆ W')
    (hs : IsUnit (toK x p.s)) (hψ : Continuous (psi x p hs))
    (hs' : IsUnit (toK x p'.s)) (hψ' : Continuous (psi x p' hs')),
    x ∈ rationalOpen P p.T p.s → x ∈ rationalOpen P p'.T p'.s →
    germ W x hx f = germ W' x hx' f' →
      psiHat x p hs hψ (f.1 ⟨p, hpW⟩) = psiHat x p' hs' hψ' (f'.1 ⟨p', hpW'⟩)

/-- (H11 as a step) from H6, H8, H9, H10 and the section compatibility along the meet. -/
def H11_step (P : HuberPair A) : Prop :=
  H_basis P → (∀ (x : Spa P) p, H_isUnit_s x p) → (∀ (x : Spa P) p, H_psi_continuous x p) →
    (∀ (x : Spa P) p r c hc hT, H_psiHat_refine x p r c hc hT) → ∀ x : Spa P, H_germ_welldefined x

/-- `stalkRel` read on any one representative and chart at `x`. -/
def H_stalkRel_iff (x : Spa P) : Prop :=
  ∀ (W : Opens (TopCat.of (Spa P))) (hx : x ∈ W) (f g : structureSections P W)
    (p : RationalPresentation A) (hpW : rationalOpen P p.T p.s ⊆ W)
    (_ : x ∈ rationalOpen P p.T p.s) (hs : IsUnit (toK x p.s)) (hψ : Continuous (psi x p hs)),
    stalkRel x (germ W x hx f) (germ W x hx g) ↔
      vK x (psiHat x p hs hψ (f.1 ⟨p, hpW⟩)) ≤ vK x (psiHat x p hs hψ (g.1 ⟨p, hpW⟩))

/-- (`stalkRel_iff` as a step) from H11. -/
def stalkRel_iff_step (P : HuberPair A) : Prop :=
  (∀ x : Spa P, H_germ_welldefined x) → ∀ x : Spa P, H_stalkRel_iff x

/-- (H12) `stalkRel x` satisfies the axioms of a valuative relation. -/
structure H_stalkRel_axioms (x : Spa P) : Prop where
  /-- Totality. -/
  total (a b : Stalk x) : stalkRel x a b ∨ stalkRel x b a
  /-- Transitivity. -/
  trans {a b c : Stalk x} : stalkRel x a b → stalkRel x b c → stalkRel x a c
  /-- The ultrametric inequality. -/
  add {a b c : Stalk x} : stalkRel x a c → stalkRel x b c → stalkRel x (a + b) c
  /-- Multiplicativity. -/
  mul_left {a b : Stalk x} (h : stalkRel x a b) (c : Stalk x) : stalkRel x (a * c) (b * c)
  /-- Cancellation by `c` with `|c(x)| ≠ 0`. -/
  mul_cancel {a b c : Stalk x} : ¬ stalkRel x c 0 → stalkRel x (a * c) (b * c) → stalkRel x a b
  /-- `|1| > |0|`. -/
  not_one_zero : ¬ stalkRel x 1 0
  /-- Commutativity of the comparison of products. -/
  mul_comm {a b : Stalk x} : stalkRel x (a * b) (b * a)

/-- (H12 as a step) from H6, H8, H9 and `stalkRel_iff`. -/
def H12_step (P : HuberPair A) : Prop :=
  H_basis P → (∀ (x : Spa P) p, H_isUnit_s x p) → (∀ (x : Spa P) p, H_psi_continuous x p) →
    (∀ x : Spa P, H_stalkRel_iff x) → ∀ x : Spa P, H_stalkRel_axioms x

/-- The stalk valuation `|·(x)|` on `𝒪_{X,x}`. -/
@[instance_reducible]
def stalkValuation (x : Spa P) (h : H_stalkRel_axioms x) : ValuativeRel (Stalk x) where
  vle := stalkRel x
  vle_total := h.total
  vle_trans := h.trans
  vle_add := h.add
  mul_vle_mul_left := h.mul_left
  vle_mul_cancel := h.mul_cancel
  not_vle_one_zero := h.not_one_zero
  vle_mul_comm := h.mul_comm

/-- (H13) (V)'s continuity of the stalk valuations on `Spa(A, A⁺)`. -/
def H_isOpen_vlt (P : HuberPair A) (h : ∀ x : Spa P, H_stalkRel_axioms x) : Prop :=
  ∀ (x : Spa P) (U : Opens (TopCat.of (Spa P))) (hx : x ∈ U) (b : structureSections P U),
    IsOpen {a : (Spa.structurePresheaf P).obj (op U) |
      ¬ (stalkValuation x (h x)).vle (germ U x hx b) (germ U x hx a)}

/-- (H13 as a step) from H6, H8, H9 and `stalkRel_iff`. -/
def H13_step (P : HuberPair A) : Prop :=
  H_basis P → (∀ (x : Spa P) p, H_isUnit_s x p) → (∀ (x : Spa P) p, H_psi_continuous x p) →
    (∀ x : Spa P, H_stalkRel_iff x) → ∀ h : (∀ x : Spa P, H_stalkRel_axioms x), H_isOpen_vlt P h

end StalkValuation
