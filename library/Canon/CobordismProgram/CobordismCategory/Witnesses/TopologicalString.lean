import Canon.CobordismProgram.CobordismCategory
import Canon.CobordismProgram.CobordismCategory.Witnesses.StrictLift
import Canon.Lemmas.Manifold.ConnectedSum.Interior

/-!
# The strings of the topological cobordism category are points of the nerve

The objects of the topological cobordism category of a tangential structure `θ`, closed manifolds
with a strict lift of their stabilised Gauss map, are objects without parameters of the cobordism
category of `θ*γ_d`: the structure of the product with the line sends each tangent vector to itself.
In the same way its morphisms are bordisms. So each string of morphisms is a point of the nerve. It
is determined by that point, and faces go to faces.

## Main definitions

* `CobordismProgram.StrictLift.object`, `CobordismProgram.StrictLift.bordism`: the objects and the
  morphisms.
* `CobordismProgram.StrictLift.string`: the strings.

## Main results

* `CobordismProgram.StrictLift.string_injective`, `CobordismProgram.StrictLift.map_string`.
-/

open CategoryTheory Bundle HigherBord Manifold Set Topology Function Simplicial Opposite
open scoped ContDiff

noncomputable section

namespace CobordismProgram.StrictLift

variable {N : ℕ}

/-- Changing the time of a point. -/
theorem update_ambient (v : EuclideanSpace ℝ (Fin N)) (s t : ℝ) :
    (GMTW.ambient N (v, s)).update 0 t = GMTW.ambient N (v, t) := by
  refine DFunLike.coe_injective ((Finsupp.coe_update _ _ _).trans ?_)
  rw [coe_ambient, coe_ambient]
  funext n
  cases n with
  | zero => simp [timeFirst, place_snd]
  | succ n => simp [timeFirst, place]

theorem ambient_zero (v : EuclideanSpace ℝ (Fin N) × ℝ) : GMTW.ambient N v 0 = v.2 :=
  (congrFun (coe_ambient v) 0).trans (place_snd v 0)

variable {d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, TopCat.infiniteGrassmannian d)}

/-- The graphs of two sets agree at a point if the sets agree above it. -/
theorem mem_liftGraph_congr {Gr Gr' : Set ((ℕ →₀ ℝ) × X)}
    {z : GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) 1 0}
    (h : ∀ p : ℕ →₀ ℝ, p 0 = graphTime z → ((p, z.2.proj) ∈ Gr ↔ (p, z.2.proj) ∈ Gr')) :
    z ∈ liftGraph θ Gr ↔ z ∈ liftGraph θ Gr' :=
  and_congr_left fun _ => exists_congr fun p => and_congr_left fun hp => h p (congrFun hp 0)

theorem liftGraph_union (Gr Gr' : Set ((ℕ →₀ ℝ) × X)) :
    liftGraph θ (Gr ∪ Gr') = liftGraph θ Gr ∪ liftGraph θ Gr' := by
  ext z
  constructor
  · rintro ⟨⟨p, hp | hp, h⟩, hv⟩
    exacts [.inl ⟨⟨p, hp, h⟩, hv⟩, .inr ⟨⟨p, hp, h⟩, hv⟩]
  · rintro (⟨⟨p, hp, h⟩, hv⟩ | ⟨⟨p, hp, h⟩, hv⟩)
    exacts [⟨⟨p, .inl hp, h⟩, hv⟩, ⟨⟨p, .inr hp, h⟩, hv⟩]

/-- A set is determined by the graph of its lift. -/
theorem liftGraph_injective : Injective (liftGraph θ) := fun Gr Gr' h => by
  have key : ∀ (G : Set ((ℕ →₀ ℝ) × X)) (q : (ℕ →₀ ℝ) × X), q ∈ G ↔
      ((((fun n => q.1 (n + 1)), (fun _ => q.1 0), ExtSimplex.vertex 0), (0, 0)),
        (⟨q.2, 0⟩ : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ))) ∈
          liftGraph θ G := fun G q => by
    have ht : ⇑q.1 = timeFirst ((fun n => q.1 (n + 1)), fun _ => q.1 0) := funext fun n => by
      cases n <;> rfl
    refine ⟨fun hq => ⟨⟨q.1, hq, ht⟩, funext fun n => by cases n <;> rfl⟩, ?_⟩
    rintro ⟨⟨p, hp, hpz⟩, -⟩
    obtain rfl : p = q.1 := DFunLike.coe_injective (hpz.trans ht.symm)
    exact hp
  ext q
  rw [key, h, ← key]

/-! ### Objects -/

omit [TopologicalSpace X] in
/-- The product with the line of a slice at a time. -/
def cylinderOf (o : ℝ × Set ((ℕ →₀ ℝ) × X)) : Set ((ℕ →₀ ℝ) × X) :=
  {q | (q.1.update 0 o.1, q.2) ∈ o.2}

omit [TopologicalSpace X] in
theorem mem_cylinderOf_restrict {Gr : Set ((ℕ →₀ ℝ) × X)} {a : ℝ} {p : ℕ →₀ ℝ} {x : X} :
    (p, x) ∈ cylinderOf (a, GMTW.restrict Gr a a) ↔ (p.update 0 a, x) ∈ Gr :=
  ⟨fun h => h.1, fun h => ⟨h, by simp [GMTW.time]⟩⟩

/-- The product of an object with the line is a structured family. -/
theorem isStructuredFamily_cylinderOf {o : ℝ × Set ((ℕ →₀ ℝ) × X)} (ho : GMTW.IsObject θ o) :
    IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d univ
      (liftGraph θ (cylinderOf o)) := by
  obtain ⟨N, M, _, _, _, _, ⟨⟨a, f, g⟩, hq⟩, rfl⟩ := ho
  simp only at hq
  let J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (d - 1)) × ℝ) _ := (𝓡 (d - 1)).prod 𝓘(ℝ, ℝ)
  let D (m : M) : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    mfderiv (𝓡 (d - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) f.1 m
  let e : M × ℝ → EuclideanSpace ℝ (Fin N) × ℝ := fun w => (f.1 w.1, w.2)
  have hf : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f.1 := f.1.contMDiff
  have hder : ∀ w u, mfderiv J 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e w u = (D w.1 u.1, u.2) := by
    intro w u
    have h1 := ((hf w.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
      (hasMFDerivAt_fst (I := 𝓡 (d - 1)) (I' := 𝓘(ℝ, ℝ)) w)
    have h2 := hasMFDerivAt_snd (I := 𝓡 (d - 1)) (I' := 𝓘(ℝ, ℝ)) w
    have h : HasMFDerivAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e w
        (((D w.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)) :=
      ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
    exact DFunLike.congr_fun h.mfderiv u
  have h : IsLift J θ e (g.comp ContinuousMap.fst) := by
    refine ⟨(hf.comp contMDiff_fst).prodMk_space contMDiff_snd, fun w w' h => Prod.ext
      (f.2.isEmbedding.injective (congrArg Prod.fst h)) (congrArg Prod.snd h :),
      isProperMap_snd_of_compactSpace, fun w u u' h => ?_, fun w => ?_⟩
    · have h1 := (hder w u).symm.trans (h.trans (hder w u'))
      exact Prod.ext ((f.2.isImmersion.isImmersionAt w.1).mfderiv_injective (by simp)
        (congrArg Prod.fst h1)) (congrArg Prod.snd h1 :)
    · refine (hq w.1).trans (le_antisymm (sup_le ?_ ?_) ?_)
      · refine (Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, ⟨(0, 1), rfl⟩, ?_⟩
        refine (congrArg (GMTW.ambient N) ((hder w (0, 1)).trans
          (Prod.ext (map_zero (D w.1)) rfl : (D w.1 0, (1 : ℝ)) = (0, 1)))).trans ?_
        simp [GMTW.ambient]
      · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        exact ⟨_, ⟨(u, 0), rfl⟩, congrArg (GMTW.ambient N) (hder w (u, 0))⟩
      · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        have h1 : GMTW.ambient N (D w.1 u.1, u.2) =
            GMTW.ambient N (D w.1 u.1, 0) + u.2 • Finsupp.single 0 1 := by simp [GMTW.ambient]
        exact ((congrArg (GMTW.ambient N) (hder w u)).trans h1) ▸ Submodule.add_mem _
          (Submodule.mem_sup_right ⟨_, ⟨u.1, rfl⟩, rfl⟩)
          (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  convert h.isStructuredFamily isOpen_univ fun _ _ => BoundarylessManifold.isInteriorPoint using 1
  refine Eq.trans (congrArg (liftGraph θ) ?_) (inter_eq_left.2 fun _ _ => trivial).symm
  ext ⟨p, x⟩
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨h1, h2⟩ : GMTW.ambient N (f.1 m, a) = p.update 0 a ∧ g m = x := Prod.mk.inj hm
    refine ⟨(m, p 0), Prod.ext ((update_ambient (f.1 m) a (p 0)).symm.trans ?_) h2⟩
    rw [h1]
    ext n
    by_cases hn : n = 0 <;> simp [hn]
  · rintro ⟨⟨m, t⟩, hm⟩
    obtain ⟨rfl, rfl⟩ : GMTW.ambient N (f.1 m, t) = p ∧ g m = x := Prod.mk.inj hm
    exact ⟨m, Prod.ext (update_ambient (f.1 m) t a).symm rfl⟩

/-- The objects of the topological cobordism category are objects without parameters. -/
def object {o : ℝ × Set ((ℕ →₀ ℝ) × X)} (ho : GMTW.IsObject θ o) :
    CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0 where
  time _ := o.1
  isSmooth_time := ⟨fun _ => o.1, contDiff_const, fun _ => rfl⟩
  cylinder := liftGraph θ (cylinderOf o)
  translate_mem c z := by
    rintro ⟨⟨p, hp, hpz⟩, hv⟩
    refine ⟨⟨p.update 0 (p 0 + c), ?_, funext fun n => ?_⟩, hv⟩
    · have h : (p.update 0 (p 0 + c)).update 0 o.1 = p.update 0 o.1 :=
        Finsupp.ext fun n => by by_cases hn : n = 0 <;> simp [hn]
      exact (congrArg (fun p' => (p', z.2.proj) ∈ o.2) h).mpr hp
    · cases n with
      | zero => simpa [timeFirst, graphTranslate] using congrFun hpz 0
      | succ n => simpa [timeFirst, graphTranslate] using congrFun hpz (n + 1)
  isFamily := isStructuredFamily_cylinderOf ho

/-- Equal data give equal objects. -/
theorem object_congr {o o' : ℝ × Set ((ℕ →₀ ℝ) × X)} (h : o = o') {ho : GMTW.IsObject θ o}
    {ho' : GMTW.IsObject θ o'} : object ho = object ho' := by
  subst h
  rfl

/-- Different objects of the topological cobordism category are different objects. -/
theorem object_injective {o o' : ℝ × Set ((ℕ →₀ ℝ) × X)} {ho : GMTW.IsObject θ o}
    {ho' : GMTW.IsObject θ o'} (h : object ho = object ho') : o = o' := by
  have ht : o.1 = o'.1 := congrArg (fun A => A.time (ExtSimplex.vertex 0)) h
  have hc : cylinderOf o = cylinderOf o' := liftGraph_injective (congrArg CobObj.cylinder h)
  have key : ∀ {o : ℝ × Set ((ℕ →₀ ℝ) × X)}, GMTW.IsObject θ o → ∀ q, q ∈ o.2 ↔
      q.1 0 = o.1 ∧ q ∈ cylinderOf o := fun {o} ho q => by
    have hu : q.1 0 = o.1 → q.1.update 0 o.1 = q.1 := fun h => h ▸ Finsupp.update_self _ _
    have h0 : q ∈ o.2 → q.1 0 = o.1 := by
      obtain ⟨N, M, _, _, _, _, p, rfl⟩ := ho
      rintro ⟨m, rfl⟩
      exact ambient_zero _
    refine ⟨fun hq => ⟨h0 hq, ?_⟩, fun ⟨h1, h2⟩ => ?_⟩
    · change (q.1.update 0 o.1, q.2) ∈ o.2
      rwa [hu (h0 hq)]
    · change (q.1.update 0 o.1, q.2) ∈ o.2 at h2
      rwa [hu h1] at h2
  exact Prod.ext ht (Set.ext fun q => by rw [key ho, key ho', ht, hc])

/-! ### Morphisms -/

variable [NeZero d]

/-- A morphism is a structured family between its ends. -/
theorem isStructuredFamily_of_isMorphism {a b : ℝ} {Gr : Set ((ℕ →₀ ℝ) × X)}
    (hm : GMTW.IsMorphism θ ((a, b), Gr)) :
    IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d
      (timeSlab (fun _ => a) fun _ => b)
      (liftGraph θ Gr ∩ {z | z.1.1.2 ∈ timeSlab (fun _ => a) fun _ => b}) := by
  obtain ⟨N, ε, M, _, _, _, _, ⟨⟨⟨a', b'⟩, f, g⟩, hab, hI, hbd, hcol, hq⟩, h⟩ := hm
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  simp only at hab hbd hq
  let S : (EuclideanSpace ℝ (Fin N) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) × ℝ :=
    (ContinuousLinearMap.id ℝ _).prodMap ((b' - a') • ContinuousLinearMap.id ℝ ℝ)
  let e : M → EuclideanSpace ℝ (Fin N) × ℝ := fun m => ((f.1 m).1, a' + (b' - a') * (f.1 m).2)
  have heS : ∀ m, e m = S (f.1 m) + (0, a') := fun m =>
    Prod.ext (by simp [e, S]) (by simp [e, S, add_comm])
  have hf : ContMDiff (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) ∞ f.1 := f.1.contMDiff
  have he : ContMDiff (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) ∞ e := by
    rw [funext heS]
    exact (S.contMDiff.comp hf).add contMDiff_const
  have hder : ∀ m u, mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e m u =
      S (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) f.1 m u) := by
    intro m u
    have h : HasMFDerivAt (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) e m
        (S.comp (mfderiv (𝓡∂ d) 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × ℝ) f.1 m)) := by
      rw [funext heS]
      exact (S.hasFDerivAt.add_const (0, a')).hasMFDerivAt.comp m
        ((hf m).mdifferentiableAt (by simp)).hasMFDerivAt
    exact DFunLike.congr_fun h.mfderiv u
  have hS : Injective S := fun v w h => Prod.ext (congrArg Prod.fst h :)
    (mul_left_cancel₀ (sub_pos.2 hab).ne' (congrArg Prod.snd h :))
  have h : IsLift (𝓡∂ d) θ e g := by
    refine ⟨he, fun m m' h => ?_, (continuous_snd.comp he.continuous).isProperMap,
      fun m u u' h => (f.2.isImmersion.isImmersionAt m).mfderiv_injective (by simp)
        (hS ((hder m u).symm.trans (h.trans (hder m u')))), fun m =>
      (hq m).trans (le_antisymm ?_ ?_)⟩
    · rw [heS, heS] at h
      exact f.2.isEmbedding.injective (hS (add_right_cancel h))
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, rfl⟩, congrArg (GMTW.ambient N) (hder m u)⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨_, ⟨u, rfl⟩, (congrArg (GMTW.ambient N) (hder m u)).symm⟩
  refine h.isStructuredFamily (isOpen_timeSlab continuous_const continuous_const) fun m hm =>
    ((𝓡∂ d).isInteriorPoint_or_isBoundaryPoint m).resolve_right fun h => ?_
  obtain ⟨h1, h2⟩ : a' < (e m).2 ∧ (e m).2 < b' := by simpa [timeSlab, place_snd] using hm
  rcases (hbd m).1 h with h0 | h0
  · simp [e, h0] at h1
  · simp [e, h0] at h2

/-- A morphism lies between its times, and near its ends it is a product. -/
theorem exists_collar_of_isMorphism {a b : ℝ} {Gr : Set ((ℕ →₀ ℝ) × X)}
    (hm : GMTW.IsMorphism θ ((a, b), Gr)) : a < b ∧ (∀ q ∈ Gr, q.1 0 ∈ Icc a b) ∧
      ∃ δ > 0, ∀ (p : ℕ →₀ ℝ) (x : X),
        (a ≤ p 0 → p 0 < a + δ → ((p, x) ∈ Gr ↔ (p.update 0 a, x) ∈ Gr)) ∧
        (p 0 ≤ b → b - δ < p 0 → ((p, x) ∈ Gr ↔ (p.update 0 b, x) ∈ Gr)) := by
  obtain ⟨N, ε, M, _, _, _, _, ⟨⟨⟨a', b'⟩, f, g⟩, hab, hI, hbd, hcol, hq⟩, h⟩ := hm
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
  simp only at hab hI hcol
  have h0 : 0 < b' - a' := sub_pos.2 hab
  set R : Set ((EuclideanSpace ℝ (Fin N) × ℝ) × X) := range fun m => (f.1 m, g m)
  set Gr : Set ((ℕ →₀ ℝ) × X) :=
    range fun m => (GMTW.ambient N ((f.1 m).1, a' + (b' - a') * (f.1 m).2), g m)
  have key : ∀ s t : ℝ, (∀ v z, ((v, s), z) ∈ R → ((v, t), z) ∈ R) → ∀ (p : ℕ →₀ ℝ) (x : X),
      p 0 = a' + (b' - a') * s → (p, x) ∈ Gr → (p.update 0 (a' + (b' - a') * t), x) ∈ Gr := by
    rintro s t hst p x hp ⟨m, hm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hm
    rw [ambient_zero] at hp
    have hs : (f.1 m).2 = s := mul_left_cancel₀ h0.ne' (add_left_cancel hp)
    obtain ⟨m', hm'⟩ := hst (f.1 m).1 (g m) ⟨m, Prod.ext (Prod.ext rfl hs) rfl⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hm'
    refine ⟨m', Prod.ext ?_ h2⟩
    simp only [h1, update_ambient]
  have key' : ∀ s t : ℝ, (∀ v z, ((v, s), z) ∈ R ↔ ((v, t), z) ∈ R) → ∀ (p : ℕ →₀ ℝ) (x : X),
      p 0 = a' + (b' - a') * s → ((p, x) ∈ Gr ↔ (p.update 0 (a' + (b' - a') * t), x) ∈ Gr) := by
    refine fun s t hst p x hp => ⟨key s t (fun v z => (hst v z).1) p x hp, fun h => ?_⟩
    have h3 := key t s (fun v z => (hst v z).2) _ x (by simp) h
    rw [← hp] at h3
    convert h3 using 2
    ext n
    by_cases hn : n = 0 <;> simp [hn]
  refine ⟨hab, ?_, (b' - a') * ε.1, mul_pos h0 ε.2, fun p x => ⟨fun h1 h2 => ?_,
    fun h1 h2 => ?_⟩⟩
  · rintro _ ⟨m, rfl⟩
    obtain ⟨h1, h2⟩ := hI m
    simp only [ambient_zero]
    constructor <;> nlinarith
  · have h3 := key' ((p 0 - a') / (b' - a')) 0 (fun v z => (hcol v z _
      (div_nonneg (sub_nonneg.2 h1) h0.le) ?_).1) p x ?_
    · simpa using h3
    · rw [div_lt_iff₀ h0]
      linarith
    · field_simp
      ring
  · have h3 := key' (1 - (b' - p 0) / (b' - a')) 1 (fun v z => (hcol v z _
      (div_nonneg (sub_nonneg.2 h1) h0.le) ?_).2) p x ?_
    · simpa using h3
    · rw [div_lt_iff₀ h0]
      linarith
    · field_simp
      ring

/-- The morphisms of the topological cobordism category are bordisms without parameters. -/
def bordism {a b : ℝ} {A B Gr : Set ((ℕ →₀ ℝ) × X)} (hA : GMTW.IsObject θ (a, A))
    (hB : GMTW.IsObject θ (b, B)) (hm : GMTW.IsMorphism θ ((a, b), Gr))
    (hGA : GMTW.restrict Gr a a = A) (hGB : GMTW.restrict Gr b b = B) :
    Bordism (object hA) (object hB) where
  graph := liftGraph θ Gr
  time_lt _ := (exists_collar_of_isMorphism hm).1
  time_le_graphTime := by
    rintro z ⟨⟨p, hp, hpz⟩, -⟩
    exact ((exists_collar_of_isMorphism hm).2.1 _ hp).1.trans_eq (congrFun hpz 0)
  graphTime_le_time := by
    rintro z ⟨⟨p, hp, hpz⟩, -⟩
    exact (congrFun hpz 0).symm.trans_le ((exists_collar_of_isMorphism hm).2.1 _ hp).2
  collar_left := by
    obtain ⟨-, -, δ, hδ, h⟩ := exists_collar_of_isMorphism hm
    refine ⟨fun _ => δ, continuous_const, fun _ => hδ, fun z h1 h2 =>
      mem_liftGraph_congr fun p hp => ?_⟩
    rw [← hGA, mem_cylinderOf_restrict]
    exact (h p _).1 (h1.trans_eq hp.symm) (hp.trans_lt h2)
  collar_right := by
    obtain ⟨-, -, δ, hδ, h⟩ := exists_collar_of_isMorphism hm
    refine ⟨fun _ => δ, continuous_const, fun _ => hδ, fun z h1 h2 =>
      mem_liftGraph_congr fun p hp => ?_⟩
    rw [← hGB, mem_cylinderOf_restrict]
    exact (h p _).2 (hp.trans_le h1) (h2.trans_eq hp.symm)
  isFamily := isStructuredFamily_of_isMorphism hm

/-! ### Strings -/

variable {k m : ℕ}

/-- The morphism between two cuts of a string. -/
def piece (x : GMTW.Chain θ k) {i j : Fin (k + 1)} (h : i < j) :
    Bordism (object (x.2.2.2.1 i)) (object (x.2.2.2.1 j)) :=
  bordism _ _ (x.2.2.2.2 i j h) (GMTW.restrict_restrict _ le_rfl (x.2.1.monotone h.le))
    (GMTW.restrict_restrict _ (x.2.1.monotone h.le) le_rfl)

/-- A string of morphisms of the topological cobordism category as a string of morphisms without
parameters. -/
def string (x : GMTW.Chain θ k) :
    ComposableArrows (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) k where
  obj i := object (x.2.2.2.1 i)
  map {i j} f := if h : i = j then eqToHom (by rw [h]) else
    CobHom.bordism (piece x (lt_of_le_of_ne (leOfHom f) h))
  map_id i := by simp
  map_comp {i j k} f g := by
    by_cases h : i = j
    · subst h
      simp
    by_cases h' : j = k
    · subst h'
      simp [h]
    have hij := lt_of_le_of_ne (leOfHom f) h
    have hjk := lt_of_le_of_ne (leOfHom g) h'
    rw [dif_neg h, dif_neg h', dif_neg (hij.trans hjk).ne]
    refine congrArg CobHom.bordism (Bordism.ext (Eq.trans (congrArg (liftGraph θ) ?_)
      (liftGraph_union _ _)))
    exact (congrArg (fun J => x.1.2 ∩ {p | GMTW.time p.1 ∈ J}) (Icc_union_Icc_eq_Icc
      (x.2.1.monotone hij.le) (x.2.1.monotone hjk.le)).symm).trans (inter_union_distrib_left _ _ _)

/-- The graphs of the morphisms of a string. -/
theorem graph?_string (x : GMTW.Chain θ k) {i j : Fin (k + 1)} (f : i ⟶ j) :
    CobHom.graph? ((string x).map f) =
      if i = j then none else some (liftGraph θ (GMTW.restrict x.1.2 (x.1.1 i) (x.1.1 j))) := by
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, show f = 𝟙 i from rfl, CategoryTheory.Functor.map_id]
    rfl
  · rw [if_neg h]
    exact congrArg CobHom.graph? (dif_neg h)

/-- **Faces of strings** are faces of points of the nerve. -/
theorem map_string (f : Fin (k + 1) ↪o Fin (m + 1)) (x : GMTW.Chain θ m) :
    ((cobordismNerve (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d).map (Quiver.Hom.op
      fun _ : Fin 1 => (SimplexCategory.Hom.mk f.toOrderHom : ⦋k⦌ ⟶ ⦋m⦌))).app (op ⦋0⦌) (string x) =
        string (GMTW.Chain.face θ f x) := by
  have h0 i := x.2.1.monotone (f.monotone (Fin.zero_le i))
  have h1 i := x.2.1.monotone (f.monotone (Fin.le_last i))
  have hobj : ∀ i, object (x.2.2.2.1 (f i)) = object ((GMTW.Chain.face θ f x).2.2.2.1 i) :=
    fun i => object_congr (congrArg (Prod.mk _) (GMTW.restrict_restrict _ (h0 i) (h1 i)).symm)
  refine CategoryTheory.Functor.ext hobj fun (i j : Fin (k + 1)) (g : i ⟶ j) =>
    CobHom.ext_graph ?_
  refine Eq.trans ?_ (CobHom.graph?_eqToHom (hobj i) (hobj j).symm _).symm
  change CobHom.graph? ((string x).map (homOfLE (f.monotone (leOfHom g)) : f i ⟶ f j)) =
    CobHom.graph? ((string (GMTW.Chain.face θ f x)).map g)
  rw [graph?_string, graph?_string]
  refine if_congr f.injective.eq_iff rfl (congrArg (fun G => some (liftGraph θ G)) ?_)
  exact (GMTW.restrict_restrict _ (h0 i) (h1 j)).symm

/-- **A string is determined by its point of the nerve.** -/
theorem string_injective : Injective (string (θ := θ) (k := k)) := by
  suffices H : ∀ x y : GMTW.Chain θ k, string x = string y → x.1.1 = y.1.1 ∧ x.1.2 ⊆ y.1.2 from
    fun x y h => Subtype.ext (Prod.ext (H x y h).1 ((H x y h).2.antisymm (H y x h.symm).2))
  intro x y h
  have ht : x.1.1 = y.1.1 := funext fun i => congrArg (fun F : ComposableArrows
    (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) k =>
      (F.obj i).time (ExtSimplex.vertex 0)) h
  refine ⟨ht, fun q hq => ?_⟩
  by_cases hk : 0 = Fin.last k
  · have h1 : cylinderOf (x.1.1 0, GMTW.restrict x.1.2 (x.1.1 0) (x.1.1 0)) =
        cylinderOf (y.1.1 0, GMTW.restrict y.1.2 (y.1.1 0) (y.1.1 0)) :=
      liftGraph_injective (congrArg (fun F : ComposableArrows
        (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) k => (F.obj 0).cylinder) h)
    have h2 : q.1 0 = x.1.1 0 := by
      have h3 := x.2.2.1 hq
      rw [← hk] at h3
      exact le_antisymm h3.2 h3.1
    have h3 : q.1.update 0 (x.1.1 0) = q.1 := by rw [← h2, Finsupp.update_self]
    have h4 : (q.1, q.2) ∈ cylinderOf (x.1.1 0, GMTW.restrict x.1.2 (x.1.1 0) (x.1.1 0)) := by
      rw [mem_cylinderOf_restrict, h3]
      exact hq
    rw [h1, mem_cylinderOf_restrict, ← congrFun ht 0, h3] at h4
    exact h4
  · have h1 := congrArg (fun F : ComposableArrows
      (CobObj (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d 0) k =>
        CobHom.graph? (F.map (homOfLE (Fin.zero_le (Fin.last k))))) h
    simp only [graph?_string, if_neg hk] at h1
    have h2 := liftGraph_injective (Option.some.inj h1)
    exact (h2.subset ⟨hq, x.2.2.1 hq⟩).1

end CobordismProgram.StrictLift
