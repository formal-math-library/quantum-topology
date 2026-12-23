import Canon.CobordismSingularities.Structured.Bord
import Canon.Lemmas.CobordismSingularities.Push

/-!
# Bordisms with conical singularities mirrored in the body coordinates

Negating every coordinate of `ℝ^∞` after the first `k`, those of the body, in the points and
vectors of the strata and of the walls of a bordism of length `k` gives a bordism again: the radial
coordinates and the coordinates of each stratum are kept as sets, and the links are not touched.

## Main definitions

* `CobordismSingularities.negBody k v`: the coordinates of `v` after the first `k` negated.
* `CobordismSingularities.negBodyGraph`, `CobordismSingularities.negBodyWall`: the same on the
  graphs of strata and of identifications of walls.

## Main results

* `CobordismSingularities.IsBundleStratum.negBody`, `CobordismSingularities.IsWallMap.negBody`.
* `CobordismSingularities.StructuredShape.IsTuple.negBody`: mirrored bordisms are bordisms.
-/

open CategoryTheory Bundle HigherBord

open scoped ContDiff

namespace CobordismSingularities

variable {n k l m : ℕ}

/-- The coordinates after the first `k` negated. -/
def negBody (k : ℕ) (v : ℕ → ℝ) : ℕ → ℝ := fun p => if p < k then v p else -(v p)

/-- Negating the body coordinates twice changes nothing. -/
theorem negBody_negBody (v : ℕ → ℝ) : negBody k (negBody k v) = v :=
  funext fun p => by by_cases h : p < k <;> simp [negBody, h]

/-- Negating the body coordinates is linear. -/
def negBodyLinear (k : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun := negBody k
  map_add' u v := funext fun p => by by_cases h : p < k <;> simp [negBody, h, add_comm]
  map_smul' a v := funext fun p => by by_cases h : p < k <;> simp [negBody, h]

/-- Negating the body coordinates of a sum negates those of the summands. -/
theorem negBody_add (u v : ℕ → ℝ) : negBody k (u + v) = negBody k u + negBody k v :=
  map_add (negBodyLinear k) u v

/-- Negating the body coordinates is continuous. -/
theorem continuous_negBody : Continuous (negBody k) :=
  continuous_pi fun p => by
    by_cases h : p < k
    · simpa [negBody, h] using continuous_apply p
    · simp only [negBody, h, if_false]
      exact continuous_neg.comp (continuous_apply p)

/-- The radial coordinates are not negated. -/
theorem negBody_single_radialCoord {i : ℕ} (hi : i < k) (a : ℝ) :
    negBody k (Pi.single (radialCoord k i) a) = Pi.single (radialCoord k i) a := by
  funext p
  by_cases h : p < k
  · simp [negBody, h]
  · have hne : p ≠ radialCoord k i := by
      unfold radialCoord
      omega
    simp [negBody, h, Pi.single_eq_of_ne hne]

/-- Negating coordinates commutes with keeping those in a set. -/
theorem indicator_negBody (s : Set ℕ) (v : ℕ → ℝ) :
    s.indicator (negBody k v) = negBody k (s.indicator v) := by
  funext p
  by_cases h : p ∈ s <;> by_cases hp : p < k <;> simp [negBody, h, hp]

/-- The first `r` coordinates with those after the first `k` negated. -/
def negBodyCLM (k r : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun p =>
    if (p : ℕ) < k then ContinuousLinearMap.proj p else -ContinuousLinearMap.proj p

/-- In finitely many coordinates negating is the map above. -/
theorem extendZero_negBodyCLM {r : ℕ} (v : Fin r → ℝ) :
    extendZero r (negBodyCLM k r v) = negBody k (extendZero r v) := by
  funext p
  by_cases hp : p < r <;> by_cases h : p < k <;> simp [negBody, negBodyCLM, extendZero, hp, h]

/-- The map in finitely many coordinates is its own inverse. -/
theorem negBodyCLM_negBodyCLM {r : ℕ} (v : Fin r → ℝ) :
    negBodyCLM k r (negBodyCLM k r v) = v :=
  extendZero_injective r (by rw [extendZero_negBodyCLM, extendZero_negBodyCLM, negBody_negBody])

section Strata

variable {j c : ℕ} {B : Type} {E : B → Type}

/-- A triple of a stratum with the body coordinates of its point and vector negated. -/
def negBodyGraph (k : ℕ) (z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l) :
    GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l :=
  (((negBody k z.1.1.1, z.1.1.2), (negBody k z.1.2.1, z.1.2.2)), z.2)

/-- Negating the body coordinates of a triple twice changes nothing. -/
theorem negBodyGraph_negBodyGraph (z : GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l) :
    negBodyGraph k (negBodyGraph k z) = z :=
  Prod.ext (Prod.ext (Prod.ext (negBody_negBody _) rfl) (Prod.ext (negBody_negBody _) rfl)) rfl

variable [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n - j))) E)]

/-- A stratum with corners along some of the first `k` hyperplanes stays one when the body
coordinates are negated. -/
theorem IsBundleStratum.negBody {K : Fin n → ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (GraphInf (EuclideanSpace ℝ (Fin (n - j))) E n l)}
    (h : IsBundleStratum c I G) (hc : c ≤ k) :
    IsBundleStratum c I fun β => negBodyGraph k ⁻¹' G β := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  let A := negBodyCLM k r
  have hAA : ∀ v, A (A v) = v := negBodyCLM_negBodyCLM
  have hinj : Function.Injective A := Function.LeftInverse.injective hAA
  have hlow : ∀ (v : Fin r → ℝ) (p : Fin r), (p : ℕ) < c → A v p = v p := fun v p hp => by
    simp [A, negBodyCLM, hp.trans_le hc]
  choose τ hτI hτM hτV using fun β => exists_push A hinj (σ β)
  refine ⟨r, τ, fun β β' hne => ?_, fun β => ⟨(hτI β).trans (hσ β).1, fun y hy p hp => ?_, ?_⟩⟩
  · change Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    refine Set.disjoint_image_of_injective ?_ (hdisj hne)
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (hinj hab.1) hab.2
  · rw [hτM] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨_, (hσ β).2.1 x hx p hp, Prod.ext ?_ rfl⟩
    show A (Function.update x.1 p (-(x.1 p))) = Function.update (A x.1) p (-(A x.1 p))
    funext q
    by_cases hq : q = p
    · subst hq
      rw [hlow _ _ hp, Function.update_self, Function.update_self, hlow _ _ hp]
    · rw [Function.update_of_ne hq]
      by_cases hk : (q : ℕ) < k <;> simp [A, negBodyCLM, hk, Function.update_of_ne hq]
  obtain ⟨-, -, F, hF, hlin, hG⟩ := hσ β
  let P : Total r n l × ((Fin r → ℝ) × (Fin n → ℝ)) →
      Total r n l × ((Fin r → ℝ) × (Fin n → ℝ)) := fun q => ((A q.1.1, q.1.2), (A q.2.1, q.2.2))
  have hVinv : ∀ x ∈ (σ β).M, ∀ v : (Fin r → ℝ) × (Fin n → ℝ),
      v ∈ verticalSpace (τ β).M (A x.1, x.2) ↔ (A v.1, v.2) ∈ verticalSpace (σ β).M x := by
    intro x hx v
    rw [hτV β x hx v]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hAA]
      exact hu
    · exact fun hv => ⟨_, hv, Prod.ext (hAA v.1) rfl⟩
  have hP : ∀ q ∈ cornerBundle (τ β).M c, P q ∈ cornerBundle (σ β).M c := by
    rintro ⟨y, v⟩ ⟨⟨hy, hv⟩, hpos⟩
    rw [hτM] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    simp only [P, hAA]
    exact ⟨⟨hx, (hVinv x hx v).1 hv⟩,
      fun p hp => (hpos p hp).trans_eq (hlow _ _ hp)⟩
  have hP' : ∀ q ∈ cornerBundle (σ β).M c, P q ∈ cornerBundle (τ β).M c := by
    rintro ⟨x, v⟩ ⟨⟨hx, hv⟩, hpos⟩
    refine ⟨⟨hτM β ▸ ⟨x, hx, rfl⟩, (hVinv x hx _).2 ?_⟩,
      fun p hp => (hpos p hp).trans_eq (hlow _ _ hp).symm⟩
    simp only [P, hAA]
    exact hv
  have hPP : ∀ q, P (P q) = q := fun q => by simp only [P, hAA]
  refine ⟨fun q => F ⟨P q.1, hP q.1 q.2⟩, hF.comp (Continuous.subtype_mk ?_ _),
    fun y hy hpos => ?_, ?_⟩
  · exact (((A.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp continuous_fst)).prodMk
      ((A.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))).comp continuous_subtype_val
  · have hy' := hy
    rw [hτM] at hy'
    obtain ⟨x, hx, rfl⟩ := hy'
    obtain ⟨a, g, hg⟩ := hlin x hx fun p hp => (hpos p hp).trans_eq (hlow _ _ hp)
    let T : verticalSpace (τ β).M (A x.1, x.2) ≃ₗ[ℝ] verticalSpace (σ β).M x :=
      { toFun := fun v => ⟨(A v.1.1, v.1.2), (hVinv x hx v.1).1 v.2⟩
        map_add' := fun u v => Subtype.ext (Prod.ext (map_add A u.1.1 v.1.1) rfl)
        map_smul' := fun t v => Subtype.ext (Prod.ext (map_smul A t v.1.1) rfl)
        invFun := fun u => ⟨(A u.1.1, u.1.2), (hVinv x hx _).2 (by rw [hAA]; exact u.2)⟩
        left_inv := fun v => Subtype.ext (Prod.ext (hAA _) rfl)
        right_inv := fun v => Subtype.ext (Prod.ext (hAA _) rfl) }
    refine ⟨a, T.trans g, fun q hq => hg ⟨P q.1, hP q.1 q.2⟩ ?_⟩
    show ((A q.1.1.1, q.1.1.2) : Total r n l) = x
    rw [hq, hAA]
  · show negBodyGraph k ⁻¹' G β = _
    rw [hG]
    ext z
    constructor
    · rintro ⟨q, hq⟩
      refine ⟨⟨P q.1, hP' q.1 q.2⟩, ?_⟩
      refine Eq.trans ?_ ((congrArg (negBodyGraph k) hq).trans (negBodyGraph_negBodyGraph z))
      refine Prod.ext (Prod.ext (Prod.ext (extendZero_negBodyCLM _) rfl)
        (Prod.ext (extendZero_negBodyCLM _) rfl)) ?_
      exact congrArg F (Subtype.ext (hPP q.1))
    · rintro ⟨q, rfl⟩
      exact ⟨⟨P q.1, hP q.1 q.2⟩, Prod.ext (Prod.ext (Prod.ext (extendZero_negBodyCLM _) rfl)
        (Prod.ext (extendZero_negBodyCLM _) rfl)) rfl⟩

end Strata

section Walls

/-- The source of an identification with the body coordinates of the stratum negated. -/
def negBodySource (k : ℕ) (p : FamilyVector n l × PointVector) : FamilyVector n l × PointVector :=
  (((negBody k p.1.1.1, p.1.1.2), (negBody k p.1.2.1, p.1.2.2)), p.2)

/-- A triple of an identification with the body coordinates of stratum and wall negated. -/
def negBodyWall (k : ℕ) (w : WallGraph n l) : WallGraph n l :=
  (negBodySource k w.1, (negBody k w.2.1, negBody k w.2.2))

/-- Negating the body coordinates of a source twice changes nothing. -/
theorem negBodySource_negBodySource (p : FamilyVector n l × PointVector) :
    negBodySource k (negBodySource k p) = p :=
  Prod.ext (Prod.ext (Prod.ext (negBody_negBody _) rfl) (Prod.ext (negBody_negBody _) rfl)) rfl

/-- An identification of a wall stays one when the body coordinates are negated. -/
theorem IsWallMap.negBody {i : ℕ} (hi : i < k) {D : Set (FamilyVector n l × PointVector)}
    {W : Set (WallGraph n l)} (h : IsWallMap k i D W) :
    IsWallMap k i (negBodySource k ⁻¹' D) (negBodyWall k ⁻¹' W) := by
  obtain ⟨ι, hW, hc, hinj, hproj, hpt, hlin, hsm⟩ := h
  let N : ℕ → ℝ → ℝ := fun p t => if p < k then t else -t
  let ι' : FamilyVector n l × PointVector → PointVector := fun p =>
    (CobordismSingularities.negBody k (ι (negBodySource k p)).1,
      CobordismSingularities.negBody k (ι (negBodySource k p)).2)
  have hsrc : Continuous (negBodySource (n := n) (l := l) k) :=
    (((continuous_negBody.comp (continuous_fst.comp (continuous_fst.comp continuous_fst))).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_fst))).prodMk
      ((continuous_negBody.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst)))).prodMk continuous_snd
  have hcι : ContinuousOn (fun p => ι (negBodySource k p)) (negBodySource k ⁻¹' D) :=
    hc.comp hsrc.continuousOn fun _ hp => hp
  have hrad : ∀ v, CobordismSingularities.negBody k v (radialCoord k i) = v (radialCoord k i) :=
    fun v => if_pos (by unfold radialCoord; omega)
  refine ⟨ι', ?_, (continuous_negBody.comp_continuousOn' (continuous_fst.comp_continuousOn'
      hcι)).prodMk (continuous_negBody.comp_continuousOn' (continuous_snd.comp_continuousOn'
      hcι)), fun p hp q hq he => ?_, fun p hp => ?_, fun p hp q hq h1 h2 => ?_, fun s e => ?_,
    fun p₀ hp₀ => ?_⟩
  · subst hW
    ext w
    constructor
    · rintro ⟨q, hq, hw⟩
      have h1 : negBodySource k w.1 = q := (congrArg Prod.fst hw).symm
      refine ⟨w.1, (Set.mem_of_eq_of_mem h1 hq :), Prod.ext rfl ?_⟩
      have h2 : ι q = (CobordismSingularities.negBody k w.2.1,
        CobordismSingularities.negBody k w.2.2) := congrArg Prod.snd hw
      simp only [ι', h1, h2, negBody_negBody]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨negBodySource k p, hp, ?_⟩
      simp only [negBodyWall, ι', negBody_negBody]
  · have h1 : negBodySource k p = negBodySource k q := by
      refine hinj hp hq (Prod.ext (Prod.ext ?_ ?_) (congrArg (fun x => x.2) he :))
      · simpa [ι', negBody_negBody] using
          congrArg (fun x => CobordismSingularities.negBody k x.1.1) he
      · simpa [ι', negBody_negBody] using
          congrArg (fun x => CobordismSingularities.negBody k x.1.2) he
    rw [← negBodySource_negBodySource (k := k) p, h1, negBodySource_negBodySource]
  · obtain ⟨h1, h2, h3, h4⟩ := hproj _ hp
    refine ⟨?_, ?_, (hrad _).trans h3, (hrad _).trans h4⟩
    · rw [indicator_negBody, h1]
      exact negBody_negBody _
    · rw [indicator_negBody, h2]
      exact negBody_negBody _
  · exact congrArg (CobordismSingularities.negBody k) (hpt _ hp _ hq
      (congrArg (fun x : TotalInf n l =>
        ((CobordismSingularities.negBody k x.1, x.2) : TotalInf n l)) h1) h2)
  · obtain ⟨L, hL⟩ := hlin (CobordismSingularities.negBody k s.1, s.2) e
    refine ⟨negBodyLinear k ∘ₗ L ∘ₗ ((negBodyLinear k).prodMap LinearMap.id).prodMap
      LinearMap.id, fun p hp h1 h2 => ?_⟩
    subst h1
    exact congrArg (CobordismSingularities.negBody k) (hL _ hp rfl h2)
  · obtain ⟨U, hU, hpU, r, r', Ψ, ⟨hΨ, hΨc⟩, hr⟩ := hsm _ hp₀
    let M : TotalInf n l → TotalInf n l := fun x => (CobordismSingularities.negBody k x.1, x.2)
    have hM : Continuous M := (continuous_negBody.comp continuous_fst).prodMk continuous_snd
    let A := negBodyCLM k r'
    refine ⟨M ⁻¹' U, hU.preimage hM, hpU, r, r', fun x e => A (Ψ (M x) e),
      ⟨fun x hx => A.contDiff.comp (hΨ _ hx), fun q => ?_⟩, fun p hp hs h0 => ?_⟩
    · refine ContinuousOn.congr ((ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin q => Fin r → ℝ) (Fin r' → ℝ) (Fin r' → ℝ) A).continuous.comp_continuousOn
        ((hΨc q).comp (f := fun p : TotalInf n l × (Fin r → ℝ) => (M p.1, p.2))
          ((hM.comp continuous_fst).prodMk continuous_snd).continuousOn fun p hp => hp))
        fun p hp => ?_
      exact A.iteratedFDeriv_comp_left (hΨ _ hp.1).contDiffAt (WithTop.coe_le_coe.2 le_top)
    · have h0' : (negBodySource k p).1.2 = 0 := by
        show ((CobordismSingularities.negBody k p.1.2.1, p.1.2.2) : (ℕ → ℝ) × (Fin n → ℝ)) = 0
        rw [h0]
        exact Prod.ext (map_zero (negBodyLinear k)) rfl
      obtain ⟨e, u, he, hι⟩ := hr _ hp hs h0'
      refine ⟨e, u, he, ?_⟩
      have hd : fderiv ℝ (fun e => A (Ψ (M p.1.1) e)) e u = A (fderiv ℝ (Ψ (M p.1.1)) e u) :=
        congrArg (fun L : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ) => L u)
          (A.hasFDerivAt.comp e ((hΨ _ hs).differentiable (by simp) e).hasFDerivAt).fderiv
      simp only [ι', hι, hd, A, extendZero_negBodyCLM]
      rfl

end Walls

namespace StructuredShape

variable {X : StructuredShape n k}

/-- The body coordinates of strata and walls of a bordism negated give a bordism. -/
theorem IsTuple.negBody {K : Fin n → ℕ} {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : ∀ j : Fin (k + 1), Fin m → Set (X.Graph j l)}
    {W : ∀ (i : Fin k) (_ : Fin ((i : ℕ) + 1)), Fin m → Set (WallGraph n l)}
    (h : X.IsTuple I G W) :
    X.IsTuple I (fun j β => negBodyGraph k ⁻¹' G j β) fun i j β => negBodyWall k ⁻¹' W i j β := by
  refine ⟨fun j => (h.1 j).negBody (Nat.sub_le _ _), fun j β z hz p hp => ?_, fun i j β => ?_,
    fun i j β => ?_, fun i i' j β => ?_, h.isDatumShape⟩
  · obtain ⟨h1, h2⟩ := h.2.1 j β _ hz p hp
    by_cases hk : p < k <;>
      exact ⟨by simpa [negBodyGraph, CobordismSingularities.negBody, hk] using h1,
        by simpa [negBodyGraph, CobordismSingularities.negBody, hk] using h2⟩
  · have e : X.wallDomain i j (negBodyGraph k ⁻¹' G i.succ β) =
        negBodySource k ⁻¹' X.wallDomain i j (G i.succ β) := by
      ext p
      constructor
      · rintro ⟨zS, hS, zE, hE, hx, rfl⟩
        exact ⟨negBodyGraph k zS, hS, zE, hE, hx, rfl⟩
      · rintro ⟨zS, hS, zE, hE, hx, hp⟩
        refine ⟨negBodyGraph k zS, ?_, zE, hE, hx, ?_⟩
        · show negBodyGraph k (negBodyGraph k zS) ∈ G i.succ β
          rwa [negBodyGraph_negBodyGraph]
        · rw [← negBodySource_negBodySource (k := k) p, hp]
          rfl
    rw [e]
    exact (h.2.2.1 i j β).negBody i.isLt
  · obtain ⟨ε, hc, hpos, hcol⟩ := h.2.2.2.1 i j β
    refine ⟨ε, hc, hpos, fun z hz => ?_⟩
    have hr : (negBodyGraph k z).1.1.1 (radialCoord k i) = z.1.1.1 (radialCoord k i) :=
      if_pos (by unfold radialCoord; omega)
    refine (hcol (negBodyGraph k z) (hr.trans_lt hz)).trans ⟨?_, ?_⟩
    · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩
      refine ⟨negBodyGraph k zS, ?_, zE, hE,
        (CobordismSingularities.negBody k p.1, CobordismSingularities.negBody k p.2),
        ?_, a, b, ha, hv, ?_, ?_, h3⟩
      · show negBodyGraph k (negBodyGraph k zS) ∈ G i.succ β
        rwa [negBodyGraph_negBodyGraph]
      · show negBodyWall k _ ∈ W i j β
        convert hp using 1
        simp [negBodyWall, negBodySource, negBodyGraph, negBody_negBody]
      · refine Prod.ext ?_ (congrArg Prod.snd h1 :)
        have h1' : CobordismSingularities.negBody k z.1.1.1 =
            Pi.single (radialCoord k i) a + p.1 := congrArg Prod.fst h1
        rw [← negBody_negBody (k := k) z.1.1.1, h1', negBody_add,
          negBody_single_radialCoord i.isLt]
      · refine Prod.ext ?_ (congrArg Prod.snd h2 :)
        have h2' : CobordismSingularities.negBody k z.1.2.1 =
            Pi.single (radialCoord k i) b + p.2 := congrArg Prod.fst h2
        rw [← negBody_negBody (k := k) z.1.2.1, h2', negBody_add,
          negBody_single_radialCoord i.isLt]
    · rintro ⟨zS, hS, zE, hE, p, hp, a, b, ha, hv, h1, h2, h3⟩
      refine ⟨negBodyGraph k zS, hS, zE, hE,
        (CobordismSingularities.negBody k p.1, CobordismSingularities.negBody k p.2),
        hp, a, b, ha, hv, ?_, ?_, h3⟩
      · refine Prod.ext ?_ (congrArg Prod.snd h1 :)
        show CobordismSingularities.negBody k z.1.1.1 = _
        rw [h1, negBody_add, negBody_single_radialCoord i.isLt]
      · refine Prod.ext ?_ (congrArg Prod.snd h2 :)
        show CobordismSingularities.negBody k z.1.2.1 = _
        rw [h2, negBody_add, negBody_single_radialCoord i.isLt]
  · obtain ⟨ε, hc, hpos, hn⟩ := h.2.2.2.2.1 i i' j β
    refine ⟨ε, hc, hpos, ?_⟩
    intro zS hS eS heS y e' p p' a a' b b' ha ha1 ha' ha'1 hv hy hp hp'
    have h₁ := i.isLt
    have h₂ : (i' : ℕ) < k := lt_trans i'.isLt i.isLt
    have key := hn (negBodyGraph k zS) hS eS heS
      (CobordismSingularities.negBody k y.1, CobordismSingularities.negBody k y.2) e'
      (CobordismSingularities.negBody k p.1, CobordismSingularities.negBody k p.2) p' a a' b b'
      ha ha1 ha' ha'1 hv hy ?_ hp'
    · refine Set.mem_preimage.2 ?_
      convert key using 1
      simp only [negBodyWall, negBodySource, negBodyGraph]
      refine Prod.ext rfl (Prod.ext ?_ ?_) <;>
      · show negBodyLinear k _ = _
        simp only [map_add, map_sub]
        simp only [negBodyLinear, LinearMap.coe_mk, AddHom.coe_mk,
          negBody_single_radialCoord h₁, negBody_single_radialCoord h₂]
    · have hp₀ := Set.mem_preimage.1 hp
      convert hp₀ using 1
      simp only [negBodyWall, negBodySource, negBodyGraph, negBody_add,
        negBody_single_radialCoord h₁]

end StructuredShape

end CobordismSingularities
