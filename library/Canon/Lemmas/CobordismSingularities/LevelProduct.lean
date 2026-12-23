import Canon.CobordismSingularities.Stratum
import Canon.Lemmas.Bordism.Higher.LocalModels
import Canon.Lemmas.CobordismSingularities.LevelSum

/-!
# Products of strata with framed level sets

A stratum of codimension `j` has a product with a framed level set in coordinates that it does not
use: points and vectors are added, and a framing of the product is a linear map of the vectors of
the level set and the values of the stratum.

## Main definitions

* `CobordismSingularities.levelProduct L H Φ G`: the graph of the product.

## Main results

* `CobordismSingularities.exists_levelModel`: the product is a family of bordisms, framed where
  the stratum has positive radial coordinates and the linear map is injective.
-/

open Function HigherBord Bundle
open scoped ContDiff

noncomputable section

namespace CobordismSingularities

variable {n j q c l l' : ℕ} {A : Type}

/-- The product of the graph `G` of a stratum of codimension `j` with the zeros of `H` in the
coordinates selected by `L`: the points, and the vectors tangent to the zeros, are added, and the
value of a vector is the image of its two parts under `Φ`. -/
def levelProduct (L : Fin q → ℕ) (H : (Fin q → ℝ) → Fin c → ℝ)
    (Φ : (Fin q → ℝ) → (Fin q → ℝ) × EuclideanSpace ℝ (Fin (n - j)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)) (G : Set (StratumGraph n j A l)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n l) :=
  {z | ∃ zS ∈ G, ∃ s u, H s = 0 ∧ fderiv ℝ H s u = 0 ∧
    z.1.1 = (zS.1.1.1 + extend L s 0, zS.1.1.2) ∧
    z.1.2 = (zS.1.2.1 + extend L u 0, zS.1.2.2) ∧ z.2 = ⟨PUnit.unit, Φ s (u, zS.2.snd)⟩}

section Natural

variable (L : Fin q → ℕ) (H : (Fin q → ℝ) → Fin c → ℝ)
  (Φ : (Fin q → ℝ) → (Fin q → ℝ) × EuclideanSpace ℝ (Fin (n - j)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n))

/-- The product with a level set commutes with restriction along maps of extended simplices. -/
theorem levelProduct_preimage (f : Fin (l' + 1) → Fin (l + 1)) (G : Set (StratumGraph n j A l)) :
    levelProduct L H Φ (GraphInf.map f ⁻¹' G) = GraphInf.map f ⁻¹' levelProduct L H Φ G := by
  ext z
  constructor
  · rintro ⟨zS, hS, s, u, hs, hu, h1, h2, h3⟩
    exact ⟨GraphInf.map f zS, hS, s, u, hs, hu, congrArg (TotalInf.map f) h1, h2, h3⟩
  · rintro ⟨zS, hS, s, u, hs, hu, h1, h2, h3⟩
    have h1' : (z.1.1.1, z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) =
      ((zS.1.1.1 + extend L s 0, zS.1.1.2) : TotalInf n l) := h1
    obtain ⟨hx, ht⟩ := Prod.mk.inj h1'
    refine ⟨(((zS.1.1.1, z.1.1.2), zS.1.2), zS.2), ?_, s, u, hs, hu, Prod.ext hx rfl, h2, h3⟩
    have : GraphInf.map f (((zS.1.1.1, z.1.1.2), zS.1.2), zS.2) = zS :=
      Prod.ext (Prod.ext (Prod.ext rfl ht) rfl) rfl
    exact this.symm ▸ hS

/-- The product with a level set commutes with cutting down in the times and the parameter. -/
theorem levelProduct_inter (B : Set ((Fin n → ℝ) × ExtSimplex l))
    (G : Set (StratumGraph n j A l)) :
    levelProduct L H Φ (G ∩ {z | z.1.1.2 ∈ B}) = levelProduct L H Φ G ∩ {z | z.1.1.2 ∈ B} := by
  ext z
  constructor
  · rintro ⟨zS, ⟨hS, hB⟩, s, u, hs, hu, h1, h2, h3⟩
    refine ⟨⟨zS, hS, s, u, hs, hu, h1, h2, h3⟩, ?_⟩
    show z.1.1.2 ∈ B
    rw [h1]
    exact hB
  · rintro ⟨⟨zS, hS, s, u, hs, hu, h1, h2, h3⟩, hB⟩
    refine ⟨zS, ⟨hS, ?_⟩, s, u, hs, hu, h1, h2, h3⟩
    change z.1.1.2 ∈ B at hB
    rwa [h1] at hB

/-- The product with a level set commutes with unions. -/
theorem levelProduct_iUnion {ι : Sort*} (G : ι → Set (StratumGraph n j A l)) :
    levelProduct L H Φ (⋃ β, G β) = ⋃ β, levelProduct L H Φ (G β) := by
  ext z
  simp only [levelProduct, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨zS, ⟨β, hS⟩, h⟩ => ⟨β, zS, hS, h⟩, fun ⟨β, zS, hS, h⟩ => ⟨zS, ⟨β, hS⟩, h⟩⟩

end Natural

/-- Every sequence that vanishes from `N` on is the extension of a vector of `ℝ^N`. -/
theorem exists_extendZero_eq {N : ℕ} {f : ℕ → ℝ} (h : ∀ p, N ≤ p → f p = 0) :
    ∃ x : Fin N → ℝ, extendZero N x = f := by
  refine ⟨fun i => f i, funext fun p => ?_⟩
  by_cases hp : p < N
  · simp [extendZero, hp]
  · simp [extendZero, hp, h p (not_lt.1 hp)]

/-- The coordinates of a vector extended by zero are continuous. -/
theorem continuous_extendZero_apply (N p : ℕ) :
    Continuous fun x : Fin N → ℝ => extendZero N x p := by
  by_cases hp : p < N
  · simpa [extendZero, hp] using continuous_apply (⟨p, hp⟩ : Fin N)
  · simpa [extendZero, hp] using continuous_const

variable {r w : ℕ} {K : Fin n → ℕ} {G : Set (StratumGraph n j A l)}
  {L : Fin q → ℕ} {H : (Fin q → ℝ) → Fin c → ℝ}
  {Φ : (Fin q → ℝ) → (Fin q → ℝ) × EuclideanSpace ℝ (Fin (n - j)) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin n)}

/-- **The model of the product.**  Let `G` be the graph of a stratum with the double `σ`, which
does not use the coordinates `L`, and let `H` have a bounded regular zero set.  The sums of the
points of `σ` and the zeros of `H` form a family of bordisms `ρ` with the intervals of `σ`, and the
product of `G` with the zeros lies over its part without negative radial coordinates.  If `Φ` is
continuous and injective on the tangent vectors at the zeros in a set `O`, it is the graph of a
framing over the sums of points with positive radial coordinates and zeros in `O`. -/
theorem exists_levelModel [NeZero n] (σ : PBordSimplex r (n - j) n K l)
    (hG : IsFramedGraph σ w G) (hL : Injective L) (hw : ∀ p, w ≤ L p)
    (hσ : ∀ x ∈ σ.M, ∀ p, extendZero r x.1 (L p) = 0) (hH : ContDiff ℝ ∞ H)
    (hd : ∀ v, H v = 0 → Surjective (fderiv ℝ H v)) (hb : Bornology.IsBounded (H ⁻¹' {0}))
    (hc : c ≤ q) (hm : n + c = n - j + q)
    (hΦc : Continuous fun p : (Fin q → ℝ) × ((Fin q → ℝ) × EuclideanSpace ℝ (Fin (n - j))) =>
      Φ p.1 p.2) {O : Set (Fin q → ℝ)}
    (hΦ : ∀ s ∈ O, H s = 0 → ∀ u v, fderiv ℝ H s u = 0 → Φ s (u, v) = 0 → u = 0 ∧ v = 0) :
    ∃ B, ∀ N ≥ B, ∃ ρ : PBordSimplex N n n K l, ρ.I = σ.I ∧
      GraphInf.support _ _ (levelProduct L H Φ G) =
        Total.toInf '' {x | x ∈ ρ.M ∧ ∀ p < w, 0 ≤ extendZero N x.1 p} ∧
      IsFramedOver ρ {x | (∀ p < w, 0 < extendZero N x.1 p) ∧
        (fun i => extendZero N x.1 (L i)) ∈ O} (levelProduct L H Φ G) := by
  classical
  obtain ⟨B, hBr, hBL, hB⟩ := exists_pBordSimplex_levelSum σ hH hd hb hL hσ hc hm
  refine ⟨B, fun N hN => ?_⟩
  obtain ⟨ρ, hρI, hρM, hρV⟩ := hB N hN
  obtain ⟨F, hF, hlin, hGF⟩ := hG
  have hzero : ∀ (x : Fin r → ℝ) (s : Fin q → ℝ) {p}, N ≤ p →
      (extendZero r x + extend L s 0 : ℕ → ℝ) p = 0 := fun x s p hp => by
    rw [Pi.add_apply, extend_apply']
    · simp [extendZero, show ¬ p < r by omega]
    · rintro ⟨i, rfl⟩
      have := hBL i
      omega
  -- the parts of a vector
  have hadd : ∀ (x y : Fin N → ℝ) p, extendZero N (x + y) p = extendZero N x p + extendZero N y p :=
    fun x y p => by simp only [extendZero]; split <;> simp
  have hsmul : ∀ (t : ℝ) (x : Fin N → ℝ) p, extendZero N (t • x) p = t * extendZero N x p :=
    fun t x p => by simp only [extendZero]; split <;> simp
  let a : (Fin N → ℝ) →ₗ[ℝ] Fin r → ℝ :=
    { toFun := fun x p => if (p : ℕ) ∈ Set.range L then 0 else extendZero N x p
      map_add' := fun x y => funext fun p => by
        simp only [Pi.add_apply, hadd]
        split_ifs <;> simp
      map_smul' := fun t x => funext fun p => by
        simp only [Pi.smul_apply, hsmul, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
  let s : (Fin N → ℝ) →ₗ[ℝ] Fin q → ℝ :=
    { toFun := fun x i => extendZero N x (L i)
      map_add' := fun x y => funext fun i => hadd x y (L i)
      map_smul' := fun t x => funext fun i => hsmul t x (L i) }
  have ha : ∀ x (p : Fin r), (p : ℕ) ∉ Set.range L → a x p = extendZero N x p :=
    fun x p h => if_neg h
  have ha' : ∀ x (p : Fin r), (p : ℕ) ∈ Set.range L → a x p = 0 := fun x p h => if_pos h
  have hs : ∀ x i, s x i = extendZero N x (L i) := fun _ _ => rfl
  have hac : Continuous a := a.continuous_of_finiteDimensional
  have hsc : Continuous s := s.continuous_of_finiteDimensional
  have hsplit : ∀ (x : Fin N → ℝ) (x' : Fin r → ℝ) (s' : Fin q → ℝ),
      (∀ p, extendZero r x' (L p) = 0) → extendZero N x = extendZero r x' + extend L s' 0 →
        a x = x' ∧ s x = s' := by
    intro x x' s' hx' hx
    constructor
    · funext p
      by_cases h : (p : ℕ) ∈ Set.range L
      · rw [ha' x p h]
        obtain ⟨i, hi⟩ := h
        have := hx' i
        rw [hi] at this
        simpa [extendZero] using this.symm
      · rw [ha x p h, hx, Pi.add_apply, extend_apply' _ _ _ h]
        simp [extendZero]
    · funext i
      rw [hs, hx, Pi.add_apply, hx', hL.extend_apply, zero_add]
  have hσv : ∀ x ∈ σ.M, ∀ v ∈ verticalSpace σ.M x, ∀ p, extendZero r v.1 (L p) = 0 :=
    fun x hx v hv p =>
      extendZero_apply_eq_zero_of_mem_verticalSpace σ (fun y hy => hσ y hy p) hx hv
  have hpt : ∀ x ∈ ρ.M, ((a x.1, x.2) : Total r n l) ∈ σ.M ∧ H (s x.1) = 0 ∧
      extendZero N x.1 = extendZero r (a x.1) + extend L (s x.1) 0 := by
    intro x hx
    rw [hρM] at hx
    obtain ⟨x', hx', hxx, s', hs', he⟩ := hx
    obtain ⟨e1, e2⟩ := hsplit x.1 x'.1 s' (hσ x' hx') he
    rw [e1, e2]
    exact ⟨(Prod.ext rfl hxx : x' = (x'.1, x.2)) ▸ hx', hs', he⟩
  have hvec : ∀ x ∈ ρ.M, ∀ v, v ∈ verticalSpace ρ.M x →
      (a v.1, v.2) ∈ verticalSpace σ.M (a x.1, x.2) ∧ fderiv ℝ H (s x.1) (s v.1) = 0 ∧
        extendZero N v.1 = extendZero r (a v.1) + extend L (s v.1) 0 := by
    intro x hx v hv
    obtain ⟨h1, h2, h3⟩ := hpt x hx
    obtain ⟨v', hv', u, hu, he, hvv⟩ := (hρV x hx _ h1 rfl _ h2 h3 v).1 hv
    obtain ⟨e1, e2⟩ := hsplit v.1 v'.1 u (hσv _ h1 v' hv') he
    rw [e1, e2]
    exact ⟨(Prod.ext rfl hvv.symm : v' = (v'.1, v.2)) ▸ hv', hu, he⟩
  -- the framing
  let P : Total N n l × ((Fin N → ℝ) × (Fin n → ℝ)) → Total r n l × ((Fin r → ℝ) × (Fin n → ℝ)) :=
    fun q => ((a q.1.1, q.1.2), (a q.2.1, q.2.2))
  let F' : Total r n l × ((Fin r → ℝ) × (Fin n → ℝ)) → EuclideanSpace ℝ (Fin (n - j)) := fun q =>
    if h : q ∈ cornerBundle σ.M w then (F ⟨q, h⟩).snd else 0
  have hF' : ∀ q (h : q ∈ cornerBundle σ.M w), F' q = (F ⟨q, h⟩).snd := fun q h => dif_pos h
  have hF'c : ContinuousOn F' (cornerBundle σ.M w) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_snd.comp ((Trivial.isInducing_toProd (WithDiscreteTopology A)
      (EuclideanSpace ℝ (Fin (n - j)))).continuous.comp hF)).congr fun q => (hF' q.1 q.2).symm
  have hcorner : ∀ q ∈ verticalBundle ρ.M, (∀ p < w, 0 ≤ extendZero N q.1.1 p) →
      P q ∈ cornerBundle σ.M w := by
    intro q hq hpos
    refine ⟨⟨(hpt q.1 hq.1).1, (hvec q.1 hq.1 q.2 hq.2).1⟩, fun p hp => ?_⟩
    show 0 ≤ a q.1.1 p
    rw [ha _ _ fun ⟨i, hi⟩ => absurd (hw i) (by omega)]
    exact hpos p hp
  let T : Total N n l × ((Fin N → ℝ) × (Fin n → ℝ)) → EuclideanSpace ℝ (Fin n) := fun q =>
    Φ (s q.1.1) (s q.2.1, F' (P q))
  refine ⟨ρ, hρI, ?_, T, ?_, fun y hy hyU => ?_, fun y hyU v f => ?_⟩
  · ext y
    constructor
    · rintro ⟨z, ⟨zS, hS, s', u', hs', -, h1, -, -⟩, rfl⟩
      rw [hGF] at hS
      obtain ⟨⟨⟨x, v'⟩, hq⟩, rfl⟩ := hS
      obtain ⟨y, hy⟩ := exists_extendZero_eq (N := N) (f := extendZero r x.1 + extend L s' 0)
        fun p hp => hzero x.1 s' hp
      refine ⟨(y, x.2), ⟨?_, fun p hp => ?_⟩, (Prod.ext hy rfl : ((extendZero N y, x.2) :
        TotalInf n l) = (extendZero r x.1 + extend L s' 0, x.2)).trans h1.symm⟩
      · rw [hρM]
        exact ⟨x, hq.1.1, rfl, s', hs', hy⟩
      · show 0 ≤ extendZero N y p
        rw [hy, Pi.add_apply, extend_apply' _ _ _ fun ⟨i, hi⟩ => absurd (hw i) (by omega),
          Pi.zero_apply, add_zero]
        by_cases hpr : p < r
        · simpa [extendZero, hpr] using hq.2 ⟨p, hpr⟩ hp
        · simp [extendZero, hpr]
    · rintro ⟨y, ⟨hy, hpos⟩, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hpt y hy
      have hq := hcorner (y, 0) ⟨hy, Submodule.zero_mem _⟩ hpos
      have hS : ((((extendZero r (a y.1), y.2), (extendZero r (a 0), 0)), F ⟨P (y, 0), hq⟩) :
          StratumGraph n j A l) ∈ G := by
        rw [hGF]
        exact ⟨⟨P (y, 0), hq⟩, rfl⟩
      exact ⟨((y.toInf, (extendZero r (a 0) + extend L 0 0, 0)), ⟨PUnit.unit, _⟩),
        ⟨_, hS, s y.1, 0, h2, map_zero _, Prod.ext h3 rfl, rfl, rfl⟩, rfl⟩
  · have hP : Continuous P := by
      refine Continuous.prodMk (Continuous.prodMk ?_ ?_) (Continuous.prodMk ?_ ?_)
      · exact hac.comp (continuous_fst.comp continuous_fst)
      · exact continuous_snd.comp continuous_fst
      · exact hac.comp (continuous_fst.comp continuous_snd)
      · exact continuous_snd.comp continuous_snd
    exact hΦc.comp_continuousOn
      ((hsc.comp (continuous_fst.comp continuous_fst)).continuousOn.prodMk
        ((hsc.comp (continuous_fst.comp continuous_snd)).continuousOn.prodMk
          (hF'c.comp hP.continuousOn fun q hq => hcorner q hq.1 fun p hp => (hq.2.1 p hp).le)))
  · obtain ⟨hy1, hy2, -⟩ := hpt y hy
    have hpos := fun p hp => (hyU.1 p hp).le
    obtain ⟨a₀, e, he⟩ := hlin (a y.1, y.2) hy1 fun p hp =>
      (hcorner (y, 0) ⟨hy, Submodule.zero_mem _⟩ hpos).2 p hp
    let R : verticalSpace ρ.M y →ₗ[ℝ] verticalSpace σ.M (a y.1, y.2) :=
      ((a.prodMap LinearMap.id).comp (verticalSpace ρ.M y).subtype).codRestrict _
        fun u => (hvec y hy u.1 u.2).1
    let t : verticalSpace ρ.M y →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Φ (s y.1)).comp (((s.comp (LinearMap.fst ℝ _ _)).comp (verticalSpace ρ.M y).subtype).prod
        (e.toLinearMap.comp R))
    have ht : ∀ u, T (y, u.1) = t u := fun u => by
      have hq := hcorner (y, u.1) ⟨hy, u.2⟩ hpos
      show Φ (s y.1) (s u.1.1, F' (P (y, u.1))) = Φ (s y.1) (s u.1.1, e (R u))
      rw [hF' _ hq, he ⟨P (y, u.1), hq⟩ rfl]
      rfl
    have hinj : Injective t := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      obtain ⟨h1, h2⟩ := hΦ (s y.1) hyU.2 hy2 (s u.1.1) (e (R u)) (hvec y hy u.1 u.2).2.1 hu
      have h3 := congrArg Subtype.val (e.map_eq_zero_iff.1 h2)
      have h4 : a u.1.1 = 0 := congrArg Prod.fst h3
      have h5 : u.1.2 = 0 := congrArg Prod.snd h3
      have h6 := (hvec y hy u.1 u.2).2.2
      rw [h1, h4] at h6
      refine Subtype.ext (Prod.ext (extendZero_injective N (h6.trans ?_)) h5)
      funext p
      by_cases hp : ∃ i, L i = p
      · obtain ⟨i, rfl⟩ := hp
        simp [hL.extend_apply, extendZero]
      · simp [extend_apply' _ _ _ hp, extendZero]
    refine ⟨t.linearEquivOfInjective hinj ?_, ht⟩
    rw [ρ.finrank_verticalSpace hy, finrank_euclideanSpace_fin]
  · constructor
    · rintro ⟨zS, hS, s', u', hs', hu', h1, h2, h3⟩
      rw [hGF] at hS
      obtain ⟨⟨⟨x, v'⟩, hq⟩, rfl⟩ := hS
      obtain ⟨h1, hyx⟩ := Prod.mk.inj h1
      have hyM : y ∈ ρ.M := by
        rw [hρM]
        exact ⟨x, hq.1.1, hyx.symm, s', hs', h1⟩
      obtain ⟨u, hu⟩ := exists_extendZero_eq (N := N) (f := extendZero r v'.1 + extend L u' 0)
        fun p hp => hzero v'.1 u' hp
      have hv : ((u, v'.2) : (Fin N → ℝ) × (Fin n → ℝ)) ∈ verticalSpace ρ.M y :=
        (hρV y hyM x hq.1.1 hyx.symm s' hs' h1 _).2 ⟨v', hq.1.2, u', hu', hu, rfl⟩
      refine ⟨(u, v'.2), ⟨hyM, hv⟩, ?_, ?_⟩
      · exact (Prod.ext hu rfl : ((extendZero N u, v'.2) : (ℕ → ℝ) × (Fin n → ℝ)) =
          (extendZero r v'.1 + extend L u' 0, v'.2)).trans h2.symm
      · obtain ⟨e1, e2⟩ := hsplit y.1 x.1 s' (hσ x hq.1.1) h1
        obtain ⟨e3, e4⟩ := hsplit u v'.1 u' (hσv x hq.1.1 v' hq.1.2) hu
        have e5 : P (y, (u, v'.2)) = (x, v') := Prod.ext (Prod.ext e1 hyx) (Prod.ext e3 rfl)
        have e6 : T (y, (u, v'.2)) = Φ s' (u', (F ⟨(x, v'), hq⟩).snd) := by
          show Φ (s y.1) (s u, F' (P (y, (u, v'.2)))) = _
          rw [e2, e4, e5, hF' _ hq]
        rw [e6]
        exact h3
    · rintro ⟨u, hu, rfl, rfl⟩
      have hq := hcorner (y, u) hu fun p hp => (hyU.1 p hp).le
      obtain ⟨h1, h2, h3⟩ := hpt y hu.1
      obtain ⟨h4, h5, h6⟩ := hvec y hu.1 u hu.2
      have hS : ((((extendZero r (a y.1), y.2), (extendZero r (a u.1), u.2)), F ⟨P (y, u), hq⟩) :
          StratumGraph n j A l) ∈ G := by
        rw [hGF]
        exact ⟨⟨P (y, u), hq⟩, rfl⟩
      have h7 : T (y, u) = Φ (s y.1) (s u.1, (F ⟨P (y, u), hq⟩).snd) := by
        show Φ (s y.1) (s u.1, F' (P (y, u))) = _
        rw [hF' _ hq]
      rw [h7]
      exact ⟨_, hS, s y.1, s u.1, h2, h5, Prod.ext h3 rfl, Prod.ext h6 rfl, rfl⟩

end CobordismSingularities
