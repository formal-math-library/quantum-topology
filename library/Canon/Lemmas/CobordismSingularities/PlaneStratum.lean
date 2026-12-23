import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.CobordismSingularities.PlaneSimplex
import Canon.Lemmas.CobordismSingularities.Push
import Canon.Lemmas.CobordismSingularities.Structured.ProductStrata

/-!
# Strata after a change of a radial coordinate and a time

The doubles of a stratum are moved in the plane of a radial coordinate and a time, and its framing
with them.

## Main results

* `CobordismSingularities.IsFramedGraph.comap`: a framing read through a map of corner bundles.
* `CobordismSingularities.IsStratum.exists_lt`: a stratum in a space of more coordinates.
* `CobordismSingularities.IsStratum.planeGraph`: the moved stratum.
-/

open Bundle Function HigherBord
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

variable {r r' n N j b c l m : ℕ} {L : Type} {K K' : Fin n → ℕ}

/-- A framing may be read through a map of points and vectors that is injective and linear on
vertical vectors. -/
theorem IsFramedGraph.comap {σ : PBordSimplex r (n - j) n K l}
    {τ : PBordSimplex r' (n - j) n K' l} {G : Set (StratumGraph n j L l)} (h : IsFramedGraph σ b G)
    {ψ : Total r' n l → Total r n l}
    {Φ : Total r' n l → (Fin r' → ℝ) × (Fin n → ℝ) → (Fin r → ℝ) × (Fin n → ℝ)}
    (hψ : Continuous ψ)
    (hΦ : Continuous fun q : Total r' n l × ((Fin r' → ℝ) × (Fin n → ℝ)) => Φ q.1 q.2)
    (hlin : ∀ x, IsLinearMap ℝ (Φ x)) (hM : ∀ x ∈ τ.M, ψ x ∈ σ.M)
    (hpos : ∀ x ∈ τ.M, (∀ p : Fin r', (p : ℕ) < b → 0 ≤ x.1 p) →
      ∀ p : Fin r, (p : ℕ) < b → 0 ≤ (ψ x).1 p)
    (hV : ∀ x ∈ τ.M, ∀ v ∈ verticalSpace τ.M x, Φ x v ∈ verticalSpace σ.M (ψ x))
    (hinj : ∀ x ∈ τ.M, ∀ v ∈ verticalSpace τ.M x, Φ x v = 0 → v = 0) :
    IsFramedGraph τ b {z | ∃ q ∈ cornerBundle τ.M b,
      z.1 = (q.1.toInf, (extendZero r' q.2.1, q.2.2)) ∧
        ((((ψ q.1).toInf, (extendZero r (Φ q.1 q.2).1, (Φ q.1 q.2).2)), z.2) :
          StratumGraph n j L l) ∈ G} := by
  obtain ⟨F, hF, hFlin, rfl⟩ := h
  let φ : cornerBundle τ.M b → cornerBundle σ.M b := fun q =>
    ⟨(ψ q.1.1, Φ q.1.1 q.1.2), ⟨hM _ q.2.1.1, hV _ q.2.1.1 _ q.2.1.2⟩, hpos _ q.2.1.1 q.2.2⟩
  refine ⟨F ∘ φ, hF.comp ?_, fun x hx hx0 => ?_, ?_⟩
  · exact Continuous.subtype_mk ((hψ.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (hΦ.comp continuous_subtype_val)) _
  · obtain ⟨a, e, he⟩ := hFlin (ψ x) (hM x hx) (hpos x hx hx0)
    let T : verticalSpace τ.M x →ₗ[ℝ] verticalSpace σ.M (ψ x) :=
      (((hlin x).mk' _).comp (verticalSpace τ.M x).subtype).codRestrict _ fun v =>
        hV x hx v.1 v.2
    have hT : Injective T := (injective_iff_map_eq_zero T).2 fun v hv =>
      Subtype.ext (hinj x hx v.1 v.2 (congrArg Subtype.val hv))
    have hdim : Module.finrank ℝ (verticalSpace τ.M x) =
        Module.finrank ℝ (verticalSpace σ.M (ψ x)) :=
      (τ.finrank_verticalSpace hx).trans (σ.finrank_verticalSpace (hM x hx)).symm
    refine ⟨a, (LinearMap.linearEquivOfInjective T hT hdim).trans e, ?_⟩
    rintro q rfl
    exact he (φ q) rfl
  · ext z
    constructor
    · rintro ⟨q, hq, h1, q', hq'⟩
      have h2 : q' = φ ⟨q, hq⟩ := by
        refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
        · exact Total.toInf_injective (congrArg (fun w => w.1.1) hq' :)
        · exact extendZero_injective r (congrArg (fun w => w.1.2.1) hq' :)
        · exact (congrArg (fun w => w.1.2.2) hq' :)
      refine ⟨⟨q, hq⟩, Prod.ext h1.symm ?_⟩
      show F (φ ⟨q, hq⟩) = z.2
      rw [← h2]
      exact (congrArg Prod.snd hq' :)
    · rintro ⟨q, rfl⟩
      exact ⟨q.1, q.2, rfl, φ q, rfl⟩

/-- The doubles of a stratum may be taken in a space of more than `c` coordinates. -/
theorem IsStratum.exists_lt {I : ∀ d : Fin n, IntSimplex (K d) l}
    {G : Fin m → Set (StratumGraph n j L l)} (h : IsStratum b I G) (c : ℕ) :
    ∃ (r : ℕ) (σ : Fin m → PBordSimplex r (n - j) n K l), c < r ∧
      Pairwise (onFun Disjoint fun β => (σ β).M) ∧
      ∀ β, (σ β).I = I ∧ IsWallSymmetric (σ β).M b ∧ IsFramedGraph (σ β) b (G β) := by
  obtain ⟨r, σ, hdisj, hσ⟩ := h
  let A : (Fin r → ℝ) →L[ℝ] (Fin (r + (c + 1)) → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun v p => extendZero r v p
      map_add' := fun v w => funext fun p => by
        simp only [extendZero, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun a v => funext fun p => by
        simp only [extendZero, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp }
  have hA : ∀ v (p : Fin r), A v (p.castAdd (c + 1)) = v p := fun v p => dif_pos p.isLt
  have hinj : Injective A := fun v w hvw => funext fun p => by rw [← hA v, hvw, hA]
  have hext : ∀ v, extendZero (r + (c + 1)) (A v) = extendZero r v := by
    intro v
    funext p
    by_cases hp : p < r + (c + 1)
    · exact dif_pos hp
    · rw [extendZero, dif_neg hp, extendZero, dif_neg (by omega)]
  choose τ hτI hτM hτV using fun β => exists_push A hinj (σ β)
  refine ⟨r + (c + 1), τ, by omega, fun β β' hne => ?_,
    fun β => ⟨(hτI β).trans (hσ β).1, fun y hy p hp => ?_, ?_⟩⟩
  · change Disjoint (τ β).M (τ β').M
    rw [hτM, hτM]
    exact Set.disjoint_image_of_injective (fun x y hxy => Prod.ext
      (hinj (congrArg (fun z : Total (r + (c + 1)) n l => z.1) hxy))
      (congrArg (fun z : Total (r + (c + 1)) n l => z.2) hxy)) (hdisj hne)
  · rw [hτM] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    by_cases hpr : (p : ℕ) < r
    · refine ⟨_, (hσ β).2.1 x hx ⟨p, hpr⟩ hp, Prod.ext (funext fun q => ?_) rfl⟩
      show extendZero r (update x.1 ⟨p, hpr⟩ (-(x.1 ⟨p, hpr⟩))) q =
        update (A x.1) p (-(A x.1 p)) q
      by_cases hq : q = p
      · subst hq
        rw [update_self, extendZero, dif_pos hpr, update_self]
        exact congrArg Neg.neg (hA x.1 ⟨q, hpr⟩).symm
      · rw [update_of_ne hq]
        show extendZero r _ (q : ℕ) = extendZero r x.1 q
        simp only [extendZero]
        split_ifs with hqr
        · exact update_of_ne (fun h : (⟨q, hqr⟩ : Fin r) = ⟨p, hpr⟩ =>
            hq (Fin.ext (congrArg Fin.val h :))) ..
        · rfl
    · have h0 : A x.1 p = 0 := dif_neg hpr
      refine ⟨x, hx, Prod.ext ?_ rfl⟩
      show A x.1 = update (A x.1) p (-(A x.1 p))
      rw [h0, neg_zero, ← h0, update_eq_self]
  · have hmem : ∀ y ∈ (τ β).M, ∃ x ∈ (σ β).M, y = (A x.1, x.2) := fun y hy => by
      rw [hτM] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, rfl⟩
    have hP : ∀ v, (fun p : Fin r => A v (p.castAdd (c + 1))) = v := fun v => funext (hA v)
    have key := (hσ β).2.2.comap (τ := τ β)
      (ψ := fun x => (fun p => x.1 (p.castAdd (c + 1)), x.2))
      (Φ := fun _ v => (fun p => v.1 (p.castAdd (c + 1)), v.2)) (by fun_prop) (by fun_prop)
      (fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hmem y hy
        simpa only [hP] using hx)
      (fun y hy h0 p hp => h0 (p.castAdd (c + 1)) hp)
      (fun y hy v hv => by
        obtain ⟨x, hx, rfl⟩ := hmem y hy
        obtain ⟨u, hu, rfl⟩ := (hτV β x hx v).1 hv
        simpa only [hP] using hu)
      (fun y hy v hv h0 => by
        obtain ⟨x, hx, rfl⟩ := hmem y hy
        obtain ⟨u, hu, rfl⟩ := (hτV β x hx v).1 hv
        simp only [hP] at h0
        rw [show u = 0 from h0]
        exact Prod.ext (map_zero A) rfl)
    convert key using 1
    ext z
    constructor
    · intro hz
      obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
      rw [hG] at hz ⊢
      obtain ⟨q, rfl⟩ := hz
      refine ⟨((A q.1.1.1, q.1.1.2), (A q.1.2.1, q.1.2.2)), ⟨⟨?_, ?_⟩, fun p hp => ?_⟩, ?_, q, ?_⟩
      · rw [hτM]
        exact ⟨q.1.1, q.2.1.1, rfl⟩
      · exact (hτV β q.1.1 q.2.1.1 _).2 ⟨q.1.2, q.2.1.2, rfl⟩
      · show 0 ≤ extendZero r q.1.1.1 p
        simp only [extendZero]
        split_ifs with hpr
        · exact q.2.2 ⟨p, hpr⟩ hp
        · exact le_rfl
      · exact Prod.ext (Prod.ext (hext _).symm rfl) (Prod.ext (hext _).symm rfl)
      · simp only [hP]
    · rintro ⟨q, ⟨⟨hq, hqv⟩, -⟩, h1, h2⟩
      obtain ⟨⟨y, v⟩, rfl⟩ : ∃ q', q' = q := ⟨q, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hmem y hq
      obtain ⟨u, hu, rfl⟩ := (hτV β x hx v).1 hqv
      simp only [hP] at h2
      have h3 : z.1 = (x.toInf, (extendZero r u.1, u.2)) :=
        h1.trans (Prod.ext (Prod.ext (hext _) rfl) (Prod.ext (hext _) rfl))
      rwa [show z = (z.1, z.2) from rfl, h3]

/-- A family that is symmetric in the first coordinates contains the reflections of its points in
them. -/
theorem IsWallSymmetric.mul_mem {M : Set (Total r n l)} (h : IsWallSymmetric M b) {ε : Fin r → ℝ}
    (hε : ∀ p, ε p = 1 ∨ (p : ℕ) < b ∧ ε p = -1) {x : Total r n l} (hx : x ∈ M) :
    ((ε * x.1, x.2) : Total r n l) ∈ M := by
  rw [← h.mem_abs_iff] at hx ⊢
  refine (congrArg (fun v : Fin r → ℝ => ((v, x.2) : Total r n l) ∈ M) (funext fun p => ?_)).mpr hx
  rcases hε p with hp | ⟨hp, hp'⟩
  · simp [hp]
  · simp [hp, hp']

/-- The vertical vectors of a family that is symmetric in the first coordinates are reflected with
its points. -/
theorem IsWallSymmetric.mul_mem_verticalSpace {σ : PBordSimplex r N n K l}
    (h : IsWallSymmetric σ.M b) {ε : Fin r → ℝ} (hε : ∀ p, ε p = 1 ∨ (p : ℕ) < b ∧ ε p = -1)
    {x : Total r n l} (hx : x ∈ σ.M) {v : (Fin r → ℝ) × (Fin n → ℝ)}
    (hv : v ∈ verticalSpace σ.M x) : (ε * v.1, v.2) ∈ verticalSpace σ.M (ε * x.1, x.2) := by
  have hε2 : ∀ v : Fin r → ℝ, ε * (ε * v) = v := fun v => funext fun p => by
    rcases hε p with hp | ⟨-, hp⟩ <;> simp [hp]
  obtain ⟨τ, -, hM, hV⟩ := exists_push (ContinuousLinearMap.mul ℝ (Fin r → ℝ) ε)
    (fun v w hvw => by rw [← hε2 v, ← hε2 w]; exact congrArg (ε * ·) hvw) σ
  have hMσ : τ.M = σ.M := by
    rw [hM]
    refine Set.Subset.antisymm ?_ fun y hy => ⟨_, h.mul_mem hε hy, Prod.ext (hε2 y.1) rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact h.mul_mem hε hy
  rw [← hMσ]
  exact (hV x hx _).2 ⟨v, hv, rfl⟩

variable {e : Fin n} {g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ × ℝ} {t₀ : ℝ}
  {I J : ∀ d, IntSimplex (K d) l}

/-- The derivatives of the functions are symmetric in the radial coordinate. -/
theorem IsPlaneChange.fderiv_neg (hg : IsPlaneChange e g t₀ I J) (x t : ℝ) (s : Fin (l + 1) → ℝ)
    (v w : ℝ) : fderiv ℝ g (-x, t, s) (-v, w, 0) =
      (-(fderiv ℝ g (x, t, s) (v, w, 0)).1, (fderiv ℝ g (x, t, s) (v, w, 0)).2) := by
  let R : (ℝ × ℝ × (Fin (l + 1) → ℝ)) →L[ℝ] ℝ × ℝ × (Fin (l + 1) → ℝ) :=
    (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ _)
  let S : ℝ × ℝ →L[ℝ] ℝ × ℝ := (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hgd : Differentiable ℝ g := hg.smooth.differentiable (by simp)
  have h1 : g ∘ R = S ∘ g := funext fun y => hg.symm y.1 y.2.1 y.2.2
  have h2 := congrArg (fun f => fderiv ℝ f (x, t, s) (v, w, 0)) h1
  simp only [fderiv_comp (x, t, s) (hgd _) R.differentiableAt,
    fderiv_comp (x, t, s) S.differentiableAt (hgd _), ContinuousLinearMap.fderiv] at h2
  exact h2

/-- The new radial coordinate is not negative exactly where the old one is not. -/
theorem IsPlaneChange.nonneg_iff (hg : IsPlaneChange e g t₀ I J) (x t : ℝ) (s : ExtSimplex l)
    (h₀ : (J e).a 0 s < t) (h₁ : t < (J e).b (Fin.last _) s) (h : t₀ ≤ (g (x, t, s.1)).2) :
    0 ≤ (g (x, t, s.1)).1 ↔ 0 ≤ x := by
  refine ⟨hg.nonneg x t s h₀ h₁ h, fun hx => not_lt.1 fun hneg => ?_⟩
  have hs := hg.symm x t s.1
  have h2 := hg.nonneg (-x) t s h₀ h₁ (by rwa [hs]) (by rw [hs]; exact (neg_pos.2 hneg).le)
  obtain rfl : x = 0 := le_antisymm (neg_nonneg.1 h2) hx
  rw [neg_zero] at hs
  have h3 : (g (0, t, s.1)).1 = -(g (0, t, s.1)).1 := congrArg Prod.fst hs
  linarith

/-- A sequence with finitely many entries whose entry `c` is changed. -/
private theorem extendZero_update {c : ℕ} (hc : c < r) (v : Fin r → ℝ) (a : ℝ) :
    extendZero r (update v ⟨c, hc⟩ a) = update (extendZero r v) c a := by
  funext p
  by_cases hp : p = c
  · subst hp
    rw [update_self, extendZero, dif_pos hc, update_self]
  · rw [update_of_ne hp]
    simp only [extendZero]
    split_ifs with hpr
    · exact update_of_ne (fun h : (⟨p, hpr⟩ : Fin r) = ⟨c, hc⟩ => hp (congrArg Fin.val h :)) ..
    · rfl

section PlaneGraph

variable {B : Type} {E : B → Type} {F : Type} {c : ℕ} (hc : c < r)

/-- The old values of a point and a vector with finitely many coordinates. -/
theorem planeGraph_toInf (x : Total r n l) (v : (Fin r → ℝ) × (Fin n → ℝ)) (w : TotalSpace F E) :
    planeGraph c e g (((x.toInf, (extendZero r v.1, v.2)), w) : GraphInf F E n l) =
      (((planeTotal ⟨c, hc⟩ e g x).toInf, (extendZero r (planeVector ⟨c, hc⟩ e g x v).1,
        (planeVector ⟨c, hc⟩ e g x v).2)), w) := by
  have hx : planePoint c e (extendZero r x.1, x.2) = (x.1 ⟨c, hc⟩, x.2.1 e, x.2.2.1) :=
    Prod.ext (dif_pos hc) rfl
  have hv : extendZero r v.1 c = v.1 ⟨c, hc⟩ := dif_pos hc
  simp only [planeGraph, hx, hv, planeTotal, planeVector, Total.toInf, extendZero_update]

/-- A triple whose old values have finitely many coordinates has finitely many coordinates. -/
theorem exists_of_planeGraph {z : GraphInf F E n l} {y : Total r n l}
    {u : (Fin r → ℝ) × (Fin n → ℝ)}
    (h : (planeGraph c e g z).1 = (y.toInf, (extendZero r u.1, u.2))) :
    ∃ x v, z.1 = (x.toInf, (extendZero r v.1, v.2)) ∧ planeTotal ⟨c, hc⟩ e g x = y ∧
      planeVector ⟨c, hc⟩ e g x v = u := by
  have hz : ∀ (f : ℕ → ℝ) (a : ℝ) (w : Fin r → ℝ), update f c a = extendZero r w →
      f = extendZero r fun p : Fin r => f p := fun f a w hf => funext fun p => by
    simp only [extendZero]
    split_ifs with hp
    · rfl
    · have h1 := congrFun hf p
      rwa [update_of_ne (by omega), extendZero, dif_neg hp] at h1
  have h1 : z.1 = (Total.toInf (r := r) (fun p => z.1.1.1 p, z.1.1.2),
      (extendZero r fun p => z.1.2.1 p, z.1.2.2)) :=
    Prod.ext (Prod.ext (hz _ _ _ (congrArg (fun q => q.1.1) h :)) rfl)
      (Prod.ext (hz _ _ _ (congrArg (fun q => q.2.1) h :)) rfl)
  refine ⟨(fun p => z.1.1.1 p, z.1.1.2), (fun p => z.1.2.1 p, z.1.2.2), h1, ?_⟩
  have h2 := planeGraph_toInf (e := e) (g := g) hc (fun p => z.1.1.1 p, z.1.1.2)
    (fun p => z.1.2.1 p, z.1.2.2) z.2
  rw [← h1] at h2
  have h3 := (congrArg Prod.fst h2).symm.trans h
  exact ⟨Total.toInf_injective (congrArg Prod.fst h3),
    Prod.ext (extendZero_injective r (congrArg (fun q => q.2.1) h3)) (congrArg (fun q => q.2.2) h3)⟩

end PlaneGraph

/-- Vectors are moved linearly. -/
theorem isLinearMap_planeVector (c : Fin r) (e : Fin n) (g : ℝ × ℝ × (Fin (l + 1) → ℝ) → ℝ × ℝ)
    (x : Total r n l) : IsLinearMap ℝ (planeVector c e g x) where
  map_add v w := by
    have h : ((v + w).1 c, (v + w).2 e, (0 : Fin (l + 1) → ℝ)) =
        (v.1 c, v.2 e, 0) + (w.1 c, w.2 e, 0) := by simp
    simp only [planeVector, h, map_add]
    exact Prod.ext (Function.update_add ..) (Function.update_add ..)
  map_smul a v := by
    have h : ((a • v).1 c, (a • v).2 e, (0 : Fin (l + 1) → ℝ)) = a • (v.1 c, v.2 e, 0) := by simp
    simp only [planeVector, h, map_smul]
    exact Prod.ext (Function.update_smul ..) (Function.update_smul ..)

section Reflections

variable {c : Fin r} {ε : Fin r → ℝ}

/-- The old values of a reflected point are those of the point, reflected. -/
theorem IsPlaneChange.planeTotal_mul (hg : IsPlaneChange e g t₀ I J) (hε : ε c = 1 ∨ ε c = -1)
    (x : Total r n l) : planeTotal c e g (ε * x.1, x.2) =
      (ε * (planeTotal c e g x).1, (planeTotal c e g x).2) := by
  have h1 : g (ε c * x.1 c, x.2.1 e, x.2.2.1) =
      (ε c * (g (x.1 c, x.2.1 e, x.2.2.1)).1, (g (x.1 c, x.2.1 e, x.2.2.1)).2) := by
    rcases hε with h | h
    · simp [h]
    · simpa [h] using hg.symm (x.1 c) (x.2.1 e) x.2.2.1
  refine Prod.ext (funext fun p => ?_) (by simp only [planeTotal, Pi.mul_apply, h1])
  by_cases hp : p = c
  · subst hp
    simp [planeTotal, h1]
  · simp [planeTotal, hp]

/-- The moved vector of a reflected vector is the moved vector, reflected. -/
theorem IsPlaneChange.planeVector_mul (hg : IsPlaneChange e g t₀ I J) (hε : ε c = 1 ∨ ε c = -1)
    (x : Total r n l) (v : (Fin r → ℝ) × (Fin n → ℝ)) :
    planeVector c e g (ε * x.1, x.2) (ε * v.1, v.2) =
      (ε * (planeVector c e g x v).1, (planeVector c e g x v).2) := by
  have h1 : fderiv ℝ g (ε c * x.1 c, x.2.1 e, x.2.2.1) (ε c * v.1 c, v.2 e, 0) =
      (ε c * (fderiv ℝ g (x.1 c, x.2.1 e, x.2.2.1) (v.1 c, v.2 e, 0)).1,
        (fderiv ℝ g (x.1 c, x.2.1 e, x.2.2.1) (v.1 c, v.2 e, 0)).2) := by
    rcases hε with h | h
    · simp [h]
    · simpa [h] using hg.fderiv_neg (x.1 c) (x.2.1 e) x.2.2.1 (v.1 c) (v.2 e)
  refine Prod.ext (funext fun p => ?_) (by simp only [planeVector, Pi.mul_apply, h1])
  by_cases hp : p = c
  · subst hp
    simp [planeVector, h1]
  · simp [planeVector, hp]

end Reflections

/-- **A stratum moved in the plane of a coordinate and a time.** -/
theorem IsStratum.planeGraph {G : Fin m → Set (StratumGraph n j L l)} {c : ℕ}
    (h : IsStratum b I G) (hg : IsPlaneChange e g t₀ I J)
    (ht₀ : ∀ β, ∀ z ∈ G β, t₀ ≤ z.1.1.2.1 e)
    (hcut : ∀ d ≤ e, ∀ (a : Fin (K d + 1)) (β : Fin m), ∀ z : StratumGraph n j L l,
      z.1.1.2 ∈ boxFamily J → planeGraph c e g z ∈ G β →
        (J d).a a z.1.1.2.2 ≤ z.1.1.2.1 d → z.1.1.2.1 d ≤ (J d).b a z.1.1.2.2 →
        ∀ w : Fin n → ℝ, ∃ z' : StratumGraph n j L l, planeGraph c e g z' ∈ G β ∧
          z'.1.1 = z.1.1 ∧ ∀ d' ≥ d, z'.1.2.2 d' = w d') :
    IsStratum b J fun β => {z | z.1.1.2 ∈ boxFamily J ∧ planeGraph c e g z ∈ G β} := by
  obtain ⟨r, σ, hc, hdisj, hσ⟩ := h.exists_lt c
  have hrange : ∀ β, ∀ z ∈ G β, ∃ q ∈ cornerBundle (σ β).M b,
      z.1 = (q.1.toInf, (extendZero r q.2.1, q.2.2)) := fun β z hz => by
    obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
    rw [hG] at hz
    obtain ⟨q, rfl⟩ := hz
    exact ⟨q.1, q.2, rfl⟩
  have hmem : ∀ β, ∀ y ∈ (σ β).M, (∀ p : Fin r, (p : ℕ) < b → 0 ≤ y.1 p) →
      ∃ w, (((y.toInf, (extendZero r 0, 0)), w) : StratumGraph n j L l) ∈ G β :=
    fun β y hy h0 => by
      obtain ⟨F, -, -, hG⟩ := (hσ β).2.2
      rw [hG]
      exact ⟨_, ⟨(y, 0), ⟨hy, Submodule.zero_mem _⟩, h0⟩, rfl⟩
  let ε : (Fin r → ℝ) → Fin r → ℝ := fun v p => if (p : ℕ) < b ∧ v p < 0 then -1 else 1
  have hε : ∀ v p, ε v p = 1 ∨ (p : ℕ) < b ∧ ε v p = -1 := fun v p => by
    by_cases hp : (p : ℕ) < b ∧ v p < 0
    · exact Or.inr ⟨hp.1, if_pos hp⟩
    · exact Or.inl (if_neg hp)
  have hε0 : ∀ v (p : Fin r), (p : ℕ) < b → 0 ≤ (ε v * v) p := fun v p hp => by
    by_cases hv : v p < 0
    · simp [ε, hp, hv, hv.le]
    · simpa [ε, hp, hv] using not_lt.1 hv
  have hε2 : ∀ v w, ε v * (ε v * w) = w := fun v w => funext fun p => by
    rcases hε v p with hp | ⟨-, hp⟩ <;> simp [hp]
  have ht : ∀ β, ∀ y ∈ (σ β).M, t₀ ≤ y.2.1 e := fun β y hy => by
    obtain ⟨w, hw⟩ := hmem β _ ((hσ β).2.1.mul_mem (hε y.1) hy) (hε0 y.1)
    exact ht₀ β _ hw
  have hex : ∀ β, ∃ τ : PBordSimplex r (n - j) n K l, τ.I = J ∧
      τ.M = {x | x.2 ∈ boxFamily J ∧ planeTotal ⟨c, hc⟩ e g x ∈ (σ β).M} ∧ ∀ x ∈ τ.M, ∀ v,
        v ∈ verticalSpace τ.M x ↔
          planeVector ⟨c, hc⟩ e g x v ∈ verticalSpace (σ β).M (planeTotal ⟨c, hc⟩ e g x) := by
    intro β
    refine exists_planeSimplex (σ β) ⟨c, hc⟩ ((hσ β).1.symm ▸ hg) (ht β) ?_
    intro d hd a x hxJ hx h1 h2 w
    have hs := hε (planeTotal ⟨c, hc⟩ e g x).1
    let x' : Total r n l := (ε (planeTotal ⟨c, hc⟩ e g x).1 * x.1, x.2)
    have hx' : planeTotal ⟨c, hc⟩ e g x' = (ε (planeTotal ⟨c, hc⟩ e g x).1 *
        (planeTotal ⟨c, hc⟩ e g x).1, (planeTotal ⟨c, hc⟩ e g x).2) :=
      hg.planeTotal_mul ((hs _).imp_right And.right) x
    have hxM : planeTotal ⟨c, hc⟩ e g x' ∈ (σ β).M := hx' ▸ (hσ β).2.1.mul_mem hs hx
    obtain ⟨w', hw'⟩ := hmem β _ hxM (hx' ▸ hε0 _)
    have h0 : planeVector ⟨c, hc⟩ e g x' 0 = 0 := (isLinearMap_planeVector _ e g x').map_zero
    obtain ⟨z, hz, hz1, hz2⟩ := hcut d hd a β (((x'.toInf, (extendZero r 0, 0)), w') :
      StratumGraph n j L l) hxJ (by
        have := planeGraph_toInf (e := e) (g := g) hc x' 0 w'
        rw [h0] at this
        exact this ▸ hw') h1 h2 w
    obtain ⟨q, hq, hqz⟩ := hrange β _ hz
    obtain ⟨y, v, hy, hyq, hvq⟩ := exists_of_planeGraph hc hqz
    obtain rfl : y = x' := Total.toInf_injective ((congrArg Prod.fst hy).symm.trans hz1)
    refine ⟨(ε (planeTotal ⟨c, hc⟩ e g x).1 * v.1, v.2), ?_, fun d' hd' => ?_⟩
    · have hv := (hσ β).2.1.mul_mem_verticalSpace hs hxM (v := q.2)
        (by rw [hyq]; exact hq.1.2)
      have h3 := hg.planeVector_mul ((hs ⟨c, hc⟩).imp_right And.right) x' v
      rw [← hvq, ← h3, ← hg.planeTotal_mul ((hs _).imp_right And.right) x'] at hv
      have hxx : ((ε (planeTotal ⟨c, hc⟩ e g x).1 * x'.1, x'.2) : Total r n l) = x :=
        Prod.ext (hε2 _ _) rfl
      rwa [hxx] at hv
    · exact (congrFun (congrArg (fun q => q.2.2) hy) d').symm.trans (hz2 d' hd')
  choose τ hτI hτM hτV using hex
  have hbox : ∀ β, ∀ x ∈ (τ β).M, x.2 ∈ boxFamily J ∧ planeTotal ⟨c, hc⟩ e g x ∈ (σ β).M :=
    fun β x hx => by rwa [hτM] at hx
  have hc0 : ∀ β, ∀ x ∈ (τ β).M, ∀ p : Fin r,
      0 ≤ (planeTotal ⟨c, hc⟩ e g x).1 p ↔ 0 ≤ x.1 p := fun β x hx p => by
    obtain ⟨hJ, hM⟩ := hbox β x hx
    by_cases hp : p = ⟨c, hc⟩
    · subst hp
      have h2 := ht β _ hM
      simp only [planeTotal, update_self] at h2 ⊢
      exact hg.nonneg_iff _ _ x.2.2 (hJ e).1 (hJ e).2 h2
    · simp [planeTotal, hp]
  refine ⟨r, τ, fun β β' hne => ?_, fun β => ⟨hτI β, fun x hx p hp => ?_, ?_⟩⟩
  · exact Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 (hdisj hne) (hbox β x hx).2 (hbox β' x hx').2
  · let δ : Fin r → ℝ := update 1 p (-1)
    have hδ : ∀ q, δ q = 1 ∨ (q : ℕ) < b ∧ δ q = -1 := fun q => by
      by_cases hq : q = p
      · subst hq
        exact Or.inr ⟨hp, update_self ..⟩
      · exact Or.inl (update_of_ne hq ..)
    have hx' : (update x.1 p (-(x.1 p)), x.2) = ((δ * x.1, x.2) : Total r n l) := by
      refine Prod.ext (funext fun q => ?_) rfl
      by_cases hq : q = p
      · subst hq
        simp [δ]
      · simp [δ, hq]
    rw [hx', hτM]
    refine ⟨(hbox β x hx).1, ?_⟩
    rw [hg.planeTotal_mul ((hδ _).imp_right And.right)]
    exact (hσ β).2.1.mul_mem hδ (hbox β x hx).2
  · have key := (hσ β).2.2.comap (τ := τ β) (ψ := planeTotal ⟨c, hc⟩ e g)
      (Φ := planeVector ⟨c, hc⟩ e g) ?_ ?_ (isLinearMap_planeVector _ e g)
      (fun x hx => (hbox β x hx).2) (fun x hx h0 p hp => (hc0 β x hx p).2 (h0 p hp))
      (fun x hx v hv => (hτV β x hx v).1 hv) ?_
    · convert key using 1
      ext z
      constructor
      · rintro ⟨hJ, hz⟩
        obtain ⟨q, hq, hqz⟩ := hrange β _ hz
        obtain ⟨x, v, hx, hxq, hvq⟩ := exists_of_planeGraph hc hqz
        have hxM : x ∈ (τ β).M := by
          rw [hτM]
          exact ⟨by rwa [hx] at hJ, hxq ▸ hq.1.1⟩
        refine ⟨(x, v), ⟨⟨hxM, (hτV β x hxM v).2 ?_⟩, fun p hp => (hc0 β x hxM p).1 ?_⟩, hx, ?_⟩
        · rw [hxq, hvq]
          exact hq.1.2
        · rw [hxq]
          exact hq.2 p hp
        · rw [← planeGraph_toInf hc x v z.2, ← hx]
          exact hz
      · rintro ⟨⟨x, v⟩, ⟨⟨hxM, hv⟩, -⟩, hx, hz⟩
        refine ⟨?_, ?_⟩
        · rw [hx]
          exact (hbox β x hxM).1
        · rw [← planeGraph_toInf hc x v z.2, ← hx] at hz
          exact hz
    · have hgc := hg.smooth.continuous
      unfold planeTotal
      fun_prop
    · have hgc := hg.smooth.continuous_fderiv (by simp)
      unfold planeVector
      fun_prop
    · intro x hx v _ hv
      obtain ⟨hJ, hM⟩ := hbox β x hx
      have h2 := ht β _ hM
      simp only [planeTotal, update_self] at h2
      have h3 := hg.regular _ _ x.2.2 (hJ e).1 (hJ e).2 h2 (v.1 ⟨c, hc⟩) (v.2 e) (Prod.ext
        (by simpa [planeVector] using congrFun (congrArg Prod.fst hv) ⟨c, hc⟩)
        (by simpa [planeVector] using congrFun (congrArg Prod.snd hv) e))
      refine Prod.ext (funext fun p => ?_) (funext fun d => ?_)
      · by_cases hp : p = ⟨c, hc⟩
        · exact hp ▸ h3.1
        · simpa [planeVector, hp] using congrFun (congrArg Prod.fst hv) p
      · by_cases hd : d = e
        · exact hd ▸ h3.2
        · simpa [planeVector, hd] using congrFun (congrArg Prod.snd hv) d

end CobordismSingularities
