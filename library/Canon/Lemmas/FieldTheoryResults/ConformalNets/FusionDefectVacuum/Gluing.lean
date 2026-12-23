/-
A fusion of sectors seen inside the tensor product of its two factors.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleIndex
import Canon.Lemmas.ConformalNet.Dual.CircleSplit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.Model
import Canon.Lemmas.VonNeumann.SpatialTensor.Assoc
import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation

/-!
# A fusion inside the tensor product of its factors

Two separated arcs of the vacuum circle of the middle net represent their spatial tensor product,
so the vacuum space is resolved into two copies of itself compatibly with the two arcs. With the
resolutions of a fusion and of its two factors into the vacuum space this resolves the fusion into
the Hilbert tensor product of the factors, `a ⊠ b` going to `a ⊗ b` when `a` and `b` commute with a
black, resp. a white, interval that covers the gluing one. So the commutant of the spatial tensor
product of these two intervals acts on the fusion, and its image holds every operator whose
entries lie in the two arcs.

## Main results

* `FieldTheoryResults.ConformalNets.exists_glued_rep`: the resolution, the representation and its range.
-/

open Set VonNeumannAlgebra ConformalNet
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe instElementsRepCoe

variable {A B C : Net} {D D' : BicolouredNet A B} {E E' : BicolouredNet B C} {V : B.CircleRep}

/-- The entries, along a resolution that intertwines an interval with an arc, of an operator that
commutes with the interval commute with the arc. -/
theorem entries_mem_commutant {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {α : Type} {T : α → (X →L[ℂ] V.space)} {J J' : Interval}
    (hJ' : J'.hi - J'.lo < 4) (π : (B.alg J).Elements →⋆ₐ[ℂ] (X →L[ℂ] X))
    (hπ : IsNormalMap fun x => π x)
    (hT : ∀ i x v, T i (π x v) = V.act J' hJ' (B.map (Interval.affine J J') x) (T i v))
    {a : X →L[ℂ] X} (ha : a ∈ (IsNormalMap.range π hπ).commutant) (i j : α) :
    T i ∘L a ∘L (T j).adjoint ∈ (V.algebra J' hJ').commutant := by
  refine mem_commutant_iff.2 fun g hg => ?_
  obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hg
  obtain ⟨x, rfl⟩ : ∃ x, B.map (Interval.affine J J') x = y :=
    ⟨B.map (Interval.affine J' J) y, by
      rw [← B.map_comp, Interval.affine_comp_affine_self, B.map_id]⟩
  refine ContinuousLinearMap.ext fun w => ?_
  show V.act J' hJ' _ (T i (a ((T j).adjoint w))) = T i (a ((T j).adjoint (V.act J' hJ' _ w)))
  have hadj : (T j).adjoint (V.act J' hJ' (B.map (Interval.affine J J') x) w) =
      π x ((T j).adjoint w) := ext_inner_right ℂ fun v => by
    rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ← B.map_star, ← hT, map_star,
      ← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  rw [hadj, ← hT]
  exact congrArg (T i) (DFunLike.congr_fun
    (mem_commutant_iff.1 ha (π x) (IsNormalMap.mem_range.2 ⟨x, rfl⟩)) _)

/-- Along a resolution the intertwiners of adjoint operators are adjoint. -/
theorem IsResolution.commute_gram {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] {ν : Type}
    {T : ν → (E →L[ℂ] F)} (hT : IsResolution T) {y : F →L[ℂ] F} {a b : E →L[ℂ] E}
    (ha : ∀ k, T k ∘L a = y ∘L T k) (hb : ∀ k, T k ∘L b = star y ∘L T k) (p q : ν) :
    y * (T p ∘L (T q).adjoint) = (T p ∘L (T q).adjoint) * y := by
  have hb' : ∀ k, b.adjoint ∘L (T k).adjoint = (T k).adjoint ∘L y := fun k => by
    have h := congrArg ContinuousLinearMap.adjoint (hb k)
    rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_adjoint] at h
  have hab : b.adjoint = a := ContinuousLinearMap.ext fun v => by
    refine ((hT.hasSum_apply v).mapL b.adjoint).unique ?_
    refine (hT.hasSum_apply (a v)).congr_fun fun k => ?_
    rw [show T k (a v) = y (T k v) from DFunLike.congr_fun (ha k) v]
    exact DFunLike.congr_fun (hb' k) (T k v)
  refine ContinuousLinearMap.ext fun w => ?_
  show y (T p ((T q).adjoint w)) = T p ((T q).adjoint (y w))
  rw [← show b.adjoint ((T q).adjoint w) = (T q).adjoint (y w) from DFunLike.congr_fun (hb' q) w,
    hab]
  exact (DFunLike.congr_fun (ha p) _).symm

/-- **The commutant of a spatial tensor product along a resolution**: if the resolution lifts the
`x ⊗ y` of the two commutants, it lifts the whole commutant, normally. -/
theorem exists_rep_commutant_tensor {E H₁ H₂ : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {ν : Type} {T : ν → (E →L[ℂ] HilbertTensor H₁ H₂)} (hT : IsResolution T)
    (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂)
    (h : ∀ a ∈ M₁.commutant, ∀ b ∈ M₂.commutant,
      ∃ c : E →L[ℂ] E, ∀ k, T k ∘L c = HilbertTensor.map a b ∘L T k) :
    ∃ ρ : (spatialTensor M₁ M₂).commutant.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E),
      IsNormalMap (fun x => ρ x) ∧
        ∀ x k v, T k (ρ x v) = (x : HilbertTensor H₁ H₂ →L[ℂ] HilbertTensor H₁ H₂) (T k v) := by
  have hgen : ∀ s ∈ tensorGenerators M₁.commutant M₂.commutant, ∃ a b : E →L[ℂ] E,
      (∀ k, T k ∘L a = s ∘L T k) ∧ ∀ k, T k ∘L b = star s ∘L T k := by
    rintro s (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨a, ha⟩ := h x hx 1 (one_mem _)
      obtain ⟨b, hb⟩ := h _ (star_mem hx) 1 (one_mem _)
      refine ⟨a, b, fun k => ?_, fun k => ?_⟩
      · rw [ha, HilbertTensor.leftAmp_eq_map]
      · rw [hb, HilbertTensor.leftAmp_eq_map, HilbertTensor.star_map, star_one]
    · obtain ⟨a, ha⟩ := h 1 (one_mem _) y hy
      obtain ⟨b, hb⟩ := h 1 (one_mem _) _ (star_mem hy)
      refine ⟨a, b, fun k => ?_, fun k => ?_⟩
      · rw [ha, HilbertTensor.rightAmp_eq_map]
      · rw [hb, HilbertTensor.rightAmp_eq_map, HilbertTensor.star_map, star_one]
  obtain ⟨ρ, hρ, hρval⟩ := hT.exists_rep (Q := (spatialTensor M₁ M₂).commutant)
    (S := tensorGenerators M₁.commutant M₂.commutant) (commutant_spatialTensor M₁ M₂).le
    (spatialTensor M₁ M₂).commutant.toStarSubalgebra.subtype (isNormalMap_subtype _)
    fun s hs => ⟨⟨s, (commutant_spatialTensor M₁ M₂).ge (subset_generated _ hs)⟩, rfl, hgen s hs⟩
  refine ⟨ρ, hρ, fun x k v => ?_⟩
  obtain ⟨a, ha⟩ := hT.exists_lift (y := x.1) fun p q w => by
    have hgram : T p ∘L (T q).adjoint ∈ (spatialTensor M₁.commutant M₂.commutant).commutant :=
      mem_commutant_generated_iff.2 fun s hs => by
        obtain ⟨a, b, ha, hb⟩ := hgen s hs
        exact ⟨hT.commute_gram ha hb p q,
          hT.commute_gram hb (fun k => by rw [ha, star_star]) p q⟩
    exact (DFunLike.congr_fun (mem_commutant_iff.1 hgram x.1
      ((commutant_spatialTensor M₁ M₂).le x.2)) w)
  rw [hρval x a fun k => ContinuousLinearMap.ext (ha k)]
  exact ha k v

/-- The fusion sector's maps of one are one. -/
theorem mapFirst_mapSecond_one {H : Sector D D'} {K : Sector E E'} (G : Sector.Gluing H K)
    (ha hb) (v : G.space) :
    G.product.mapFirst G.product (1 : H.space →L[ℂ] H.space) ha
      (G.product.mapSecond G.product (1 : K.space →L[ℂ] K.space) hb v) = v := by
  refine (DFunLike.congr_fun (G.product.mapFirst_one ha) _).trans ?_
  exact DFunLike.congr_fun (G.product.ext_tmul (A := G.product.mapSecond G.product 1 hb)
    (B := 1) fun ξ η => (G.product.mapSecond_tmul G.product _ _ ξ η).trans rfl) v

/-- **The vacuum space resolved into two copies of itself**, compatibly with two separated arcs. -/
theorem exists_split_resolution (hB : B.IsConformal) (hV : V.IsVacuum) {Jl Jr : Interval}
    (hl : Jl.hi - Jl.lo < 4) (hr : Jr.hi - Jr.lo < 4) (h₁ : Jl.hi < Jr.lo)
    (h₂ : Jr.hi < Jl.lo + 4) :
    ∃ (ν : Type) (S : ν → (V.space →L[ℂ] HilbertTensor V.space V.space)), IsResolution S ∧
      (∀ l ∈ V.algebra Jl hl, ∀ r ∈ V.algebra Jr hr, ∀ k v,
        HilbertTensor.map l r (S k v) = S k (l (r v))) ∧
      ∀ g ∈ V.twoArcs Jl Jr hl hr, ∃ g' ∈ spatialTensor (V.algebra Jl hl) (V.algebra Jr hr),
        ∀ k v, S k (g v) = g' (S k v) := by
  obtain ⟨Φ, hΦ, hΦl, hΦr⟩ := V.exists_rep_spatialTensor hB hl hr h₁ h₂
  let toL : NormalStarAlgHom (B.alg Jl).alg (V.algebra Jl hl) :=
    IsNormalMap.toRange (V.act Jl hl) (V.act_normal Jl hl)
  let toR : NormalStarAlgHom (B.alg Jr).alg (V.algebra Jr hr) :=
    IsNormalMap.toRange (V.act Jr hr) (V.act_normal Jr hr)
  obtain ⟨Θ, hΘ, hΘl, hΘr⟩ := NormalStarAlgHom.exists_tensor_bijective toL toR
    ⟨fun a b h => hV.act_injective hB Jl hl (congrArg Subtype.val h),
      IsNormalMap.toRange_surjective _ _⟩
    ⟨fun a b h => hV.act_injective hB Jr hr (congrArg Subtype.val h),
      IsNormalMap.toRange_surjective _ _⟩
  obtain ⟨ν, S, hS, hSi⟩ := exists_resolution Φ hΦ
    ((spatialTensor (V.algebra Jl hl) (V.algebra Jr hr)).toStarSubalgebra.subtype.comp
      Θ.toStarAlgHom) ((isNormalMap_subtype _).comp Θ) (Subtype.val_injective.comp hΘ.1)
  refine ⟨ν, S, hS, fun l hl' r hr' k v => ?_, fun g hg => ?_⟩
  · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hl'
    obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hr'
    have h := DFunLike.congr_fun (hSi k (leftFactor _ x * rightFactor _ y)) v
    rw [map_mul, map_mul, hΦl, hΦr] at h
    refine Eq.trans ?_ h.symm
    show _ = ((Θ.toStarAlgHom (leftFactor _ x)).1 * (Θ.toStarAlgHom (rightFactor _ y)).1) (S k v)
    rw [hΘl, hΘr, HilbertTensor.map_eq_mul]
    rfl
  · obtain ⟨w, rfl⟩ := IsNormalMap.mem_range.1 ((generated_le (by
      rintro _ (h | h) <;> obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 h
      · exact IsNormalMap.mem_range.2 ⟨_, hΦl y⟩
      · exact IsNormalMap.mem_range.2 ⟨_, hΦr y⟩) : V.twoArcs Jl Jr hl hr ≤
        IsNormalMap.range Φ hΦ) hg)
    exact ⟨_, (Θ w).2, fun k v => DFunLike.congr_fun (hSi k w) v⟩

/-- An operator between two resolved spaces that commutes with two amplifications. -/
theorem adjoint_comp_comp_mem_commutant {E H₁ H₂ : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {P Q : HilbertTensor H₁ H₂ →L[ℂ] E} {g : E →L[ℂ] E}
    {z : HilbertTensor H₁ H₂ →L[ℂ] HilbertTensor H₁ H₂} {z' : E →L[ℂ] E}
    (hP : P ∘L star z = star z' ∘L P) (hQ : Q ∘L z = z' ∘L Q) (hg : z' * g = g * z') :
    z * (P.adjoint ∘L g ∘L Q) = (P.adjoint ∘L g ∘L Q) * z := by
  have h := congrArg ContinuousLinearMap.adjoint hP
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_star,
    star_star] at h
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hQ,
    ← ContinuousLinearMap.comp_assoc z', ← ContinuousLinearMap.comp_assoc g]
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def] at hg
  rw [hg]

/-- An operator whose entries along a resolution lie in a set is in every von Neumann algebra
that holds the operators carried back from that set. -/
theorem IsResolution.mem_of_entries {E F ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {T : ι → (E →L[ℂ] F)} (hT : IsResolution T) (R : VonNeumannAlgebra E)
    {S : Set (F →L[ℂ] F)} (hS : ∀ g ∈ S, ∀ p q, (T p).adjoint ∘L g ∘L T q ∈ R)
    {Op : E →L[ℂ] E} (h : ∀ p q, T p ∘L Op ∘L (T q).adjoint ∈ S) : Op ∈ R := by
  rw [← commutant_commutant R, mem_commutant_iff]
  intro Q hQ
  have hpe : ∀ p, Q ∘L (T p).adjoint ∘L T p ∘L Op = (T p).adjoint ∘L T p ∘L Op ∘L Q := fun p =>
    ContinuousLinearMap.ext fun v => by
      have h1 := ((((hT.hasSum_apply v).mapL Op).mapL (T p)).mapL (T p).adjoint).mapL Q
      have h2 := ((((hT.hasSum_apply (Q v)).mapL Op).mapL (T p)).mapL (T p).adjoint)
      refine h1.unique (h2.congr_fun fun q => ?_)
      exact (DFunLike.congr_fun (mem_commutant_iff.1 hQ _ (hS _ (h p q) p q)) v).symm
  refine ContinuousLinearMap.ext fun v => ?_
  refine ((hT.hasSum_apply (Op v)).mapL Q).unique
    ((hT.hasSum_apply (Op (Q v))).congr_fun fun p => ?_)
  exact DFunLike.congr_fun (hpe p) v

/-- An operator moved between two arcs by two resolutions commutes with what they intertwine. -/
theorem adjoint_comp_comp_mem_commutant_tensor {F H₁ H₂ : Type} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂} {N₁ N₂ : VonNeumannAlgebra F}
    {P Q : HilbertTensor H₁ H₂ →L[ℂ] HilbertTensor F F}
    {g : HilbertTensor F F →L[ℂ] HilbertTensor F F} (hg : g ∈ (spatialTensor N₁ N₂).commutant)
    (h₁ : ∀ x ∈ M₁, ∃ x' ∈ N₁, P ∘L leftAmp (star x) = leftAmp (star x') ∘L P ∧
      Q ∘L leftAmp x = leftAmp x' ∘L Q)
    (h₂ : ∀ y ∈ M₂, ∃ y' ∈ N₂, P ∘L rightAmp (star y) = rightAmp (star y') ∘L P ∧
      Q ∘L rightAmp y = rightAmp y' ∘L Q) :
    P.adjoint ∘L g ∘L Q ∈ (spatialTensor M₁ M₂).commutant := by
  obtain ⟨hg₁, hg₂⟩ := mem_commutant_spatialTensor_iff.1 hg
  refine mem_commutant_spatialTensor_iff.2 ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨x', hx', hP, hQ⟩ := h₁ x hx
    refine adjoint_comp_comp_mem_commutant ?_ hQ (hg₁ x' hx')
    simpa only [HilbertTensor.leftAmp_eq_map, HilbertTensor.star_map, star_one] using hP
  · obtain ⟨y', hy', hP, hQ⟩ := h₂ y hy
    refine adjoint_comp_comp_mem_commutant ?_ hQ (hg₂ y' hy')
    simpa only [HilbertTensor.rightAmp_eq_map, HilbertTensor.star_map, star_one] using hP

set_option maxHeartbeats 400000 in
-- the Hilbert tensor products make the unification of instances slow
/-- **A fusion inside the tensor product of its factors**: a resolution that takes `a ⊠ b` to
`a ⊗ b`, the representation along it of the commutant of the spatial tensor product of the two
covering intervals, and the operators in its range. -/
theorem exists_glued_rep (hB : B.IsConformal) (hV : V.IsVacuum) {H : Sector D D'}
    {K : Sector E E'} (G : Sector.Gluing H K) {α β : Type} {Tα : α → (H.space →L[ℂ] V.space)}
    {Tβ : β → (K.space →L[ℂ] V.space)} {T : α × β → (G.space →L[ℂ] V.space)}
    (hTα : IsResolution Tα) (hTβ : IsResolution Tβ) (hT : IsResolution T)
    (hα : ∀ (J J' : Interval) (hJ : J.IsBlack) (hJ' : J'.hi - J'.lo < 4), 1 / 6 ≤ J.lo →
        J.hi ≤ 23 / 12 → J'.lo = (3 * J.lo + 1) / 2 → J'.hi = (3 * J.hi + 1) / 2 →
          ∀ i x v, Tα i (H.black J hJ x v) =
            V.act J' hJ' (B.map (Interval.affine J J') x) (Tα i v))
    (hβ : ∀ (J J' : Interval) (hJ : J.IsWhite) (hJ' : J'.hi - J'.lo < 4), -(23 / 12) ≤ J.lo →
        J.hi ≤ -(1 / 6) → J'.lo = 3 * (J.lo + 1) / 2 → J'.hi = 3 * (J.hi + 1) / 2 →
          ∀ i x v, Tβ i (K.white J hJ x v) =
            V.act J' hJ' (B.map (Interval.affine J J') x) (Tβ i v))
    (hf : ∀ (a : H.space →L[ℂ] H.space) (ha) (b : K.space →L[ℂ] K.space) (hb) (p q : α × β) v,
        T p (G.product.mapFirst G.product a ha
            (G.product.mapSecond G.product b hb ((T q).adjoint v))) =
          Tα p.1 (a ((Tα q.1).adjoint (Tβ p.2 (b ((Tβ q.2).adjoint v))))))
    {sH sK : Interval} (hsH : sH.IsBlack) (hsK : sK.IsWhite) (hH₀ : sH.lo = 1 / 6)
    (hH₁ : sH.hi = 11 / 6) (hK₀ : sK.lo = -(11 / 6)) (hK₁ : sK.hi = -(1 / 6))
    {Jl Jr : Interval} (hl : Jl.hi - Jl.lo < 4) (hr : Jr.hi - Jr.lo < 4)
    (hl₀ : Jl.lo = -(3 / 4)) (hl₁ : Jl.hi = 3 / 4) (hr₀ : Jr.lo = 5 / 4) (hr₁ : Jr.hi = 11 / 4) :
    ∃ (ν : Type) (T' : ν → (G.space →L[ℂ] HilbertTensor H.space K.space))
      (ρ : (spatialTensor (IsNormalMap.range (H.black sH hsH) (H.black_normal sH hsH))
        (IsNormalMap.range (K.white sK hsK) (K.white_normal sK hsK))).commutant.toStarSubalgebra
          →⋆ₐ[ℂ] (G.space →L[ℂ] G.space)),
      IsResolution T' ∧
      (∀ a ∈ (IsNormalMap.range (H.black sH hsH) (H.black_normal sH hsH)).commutant,
        ∀ b ∈ (IsNormalMap.range (K.white sK hsK) (K.white_normal sK hsK)).commutant,
          ∀ ha hb k v, T' k (G.product.mapFirst G.product a ha
            (G.product.mapSecond G.product b hb v)) = HilbertTensor.map a b (T' k v)) ∧
      IsNormalMap (fun x => ρ x) ∧
      (∀ x k v, T' k (ρ x v) =
        (x : HilbertTensor H.space K.space →L[ℂ] HilbertTensor H.space K.space) (T' k v)) ∧
      ∀ Op : G.space →L[ℂ] G.space,
        (∀ p q, T p ∘L Op ∘L (T q).adjoint ∈ V.twoArcs Jl Jr hl hr) → ∃ x, ρ x = Op := by
  set Bs := IsNormalMap.range (H.black sH hsH) (H.black_normal sH hsH)
  set Ws := IsNormalMap.range (K.white sK hsK) (K.white_normal sK hsK)
  -- the vacuum space resolved into two copies of itself
  obtain ⟨ν, S, hS, hmap, hΦ⟩ :=
    exists_split_resolution hB hV hl hr (by linarith) (by linarith)
  -- operators commuting with the covering intervals have their entries in the two arcs
  let J₁ : Interval := ⟨3 / 4, 13 / 4, by norm_num⟩
  let J₂ : Interval := ⟨-(5 / 4), 5 / 4, by norm_num⟩
  have hJ₁ : J₁.hi - J₁.lo < 4 := by norm_num [J₁]
  have hJ₂ : J₂.hi - J₂.lo < 4 := by norm_num [J₂]
  have hα₁ : ∀ i x v, Tα i (H.black sH hsH x v) =
      V.act J₁ hJ₁ (B.map (Interval.affine sH J₁) x) (Tα i v) :=
    hα sH J₁ hsH hJ₁ hH₀.ge (by rw [hH₁]; norm_num) (by rw [hH₀]; norm_num [J₁])
      (by rw [hH₁]; norm_num [J₁])
  have hβ₁ : ∀ i x v, Tβ i (K.white sK hsK x v) =
      V.act J₂ hJ₂ (B.map (Interval.affine sK J₂) x) (Tβ i v) :=
    hβ sK J₂ hsK hJ₂ (by rw [hK₀]; norm_num) hK₁.le (by rw [hK₀]; norm_num [J₂])
      (by rw [hK₁]; norm_num [J₂])
  have hcomm₁ : (V.algebra J₁ hJ₁).commutant = V.algebra Jl hl := by
    let K₁ : Interval := ⟨13 / 4, 19 / 4, by norm_num⟩
    have hK₁ : K₁.hi - K₁.lo < 4 := by norm_num [K₁]
    rw [hV.commutant_algebra hB hJ₁ hK₁ rfl (by norm_num [J₁, K₁]),
      Net.CircleRep.algebra_translate hl hK₁ (by norm_num [K₁, hl₀]) (by norm_num [K₁, hl₁])]
  have hcomm₂ : (V.algebra J₂ hJ₂).commutant = V.algebra Jr hr :=
    hV.commutant_algebra hB hJ₂ hr (by norm_num [J₂, hr₀]) (by norm_num [J₂, hr₁])
  have hentA : ∀ a ∈ Bs.commutant, ∀ i j, Tα i ∘L a ∘L (Tα j).adjoint ∈ V.algebra Jl hl :=
    fun a ha i j => hcomm₁.le (entries_mem_commutant hJ₁ _ _ hα₁ ha i j)
  have hentB : ∀ b ∈ Ws.commutant, ∀ i j, Tβ i ∘L b ∘L (Tβ j).adjoint ∈ V.algebra Jr hr :=
    fun b hb i j => hcomm₂.le (entries_mem_commutant hJ₂ _ _ hβ₁ hb i j)
  -- the resolution of the fusion
  let W : α × β → (HilbertTensor H.space K.space →L[ℂ] HilbertTensor V.space V.space) :=
    fun p => HilbertTensor.map (Tα p.1) (Tβ p.2)
  have hW : IsResolution W := hTα.tensor hTβ
  have hWent : ∀ a ∈ Bs.commutant, ∀ b ∈ Ws.commutant, ∀ p q k v,
      W p (HilbertTensor.map a b ((W q).adjoint (S k v))) =
        S k (Tα p.1 (a ((Tα q.1).adjoint (Tβ p.2 (b ((Tβ q.2).adjoint v)))))) :=
    fun a ha b hb p q k v => by
      refine Eq.trans ?_ (hmap _ (hentA a ha p.1 q.1) _ (hentB b hb p.2 q.2) k v)
      show (W p ∘L HilbertTensor.map a b ∘L (W q).adjoint) (S k v) = _
      rw [HilbertTensor.adjoint_map, ← HilbertTensor.map_comp, ← HilbertTensor.map_comp]
  have h1a : ∀ n, (1 : H.space →L[ℂ] H.space) ∘L (H.firstBimodule.right n).unop =
      (H.firstBimodule.right n).unop ∘L (1 : H.space →L[ℂ] H.space) := fun n => rfl
  have h1b : ∀ n, (1 : K.space →L[ℂ] K.space) ∘L K.secondBimodule.left n =
      K.secondBimodule.left n ∘L (1 : K.space →L[ℂ] K.space) := fun n => rfl
  obtain ⟨T', hT', hWT', hint⟩ := hT.exists_transfer hW hS fun p q k v => by
    have h := (congrArg (T p) (mapFirst_mapSecond_one G h1a h1b _)).symm.trans (hf 1 h1a 1 h1b p q v)
    have h' := hWent 1 (one_mem _) 1 (one_mem _) p q k v
    rw [HilbertTensor.map_one, one_apply_eq_self] at h'
    rw [h', h]
  have hab : ∀ a ∈ Bs.commutant, ∀ b ∈ Ws.commutant, ∀ ha hb k v,
      T' k (G.product.mapFirst G.product a ha (G.product.mapSecond G.product b hb v)) =
        HilbertTensor.map a b (T' k v) := fun a ha b hb ha' hb' k v =>
    hint (G.product.mapFirst G.product a ha' ∘L G.product.mapSecond G.product b hb')
      (HilbertTensor.map a b) (fun p q k v => by
        rw [hWent a ha b hb]
        exact congrArg (S k) (hf a ha' b hb' p q v).symm) k v
  -- the representation
  have hright : ∀ a ∈ Bs.commutant, ∀ n,
      a ∘L (H.firstBimodule.right n).unop = (H.firstBimodule.right n).unop ∘L a := fun a ha n => by
    refine (mem_commutant_iff.1 ha _ (IsNormalMap.mem_range.2 ⟨B.map (Interval.Emb.incl
      (I := gluingBlack) (J := sH) (by rw [hH₀]; norm_num [gluingBlack])
      (by rw [hH₁]; norm_num [gluingBlack])) (B.map toGluingBlack n), ?_⟩)).symm
    exact H.black_incl isBlack_gluingBlack hsH _ _ _
  have hleft : ∀ b ∈ Ws.commutant, ∀ n,
      b ∘L K.secondBimodule.left n = K.secondBimodule.left n ∘L b := fun b hb n => by
    refine (mem_commutant_iff.1 hb _ (IsNormalMap.mem_range.2 ⟨B.map (Interval.Emb.incl
      (I := gluingWhite) (J := sK) (by rw [hK₀]; norm_num [gluingWhite])
      (by rw [hK₁]; norm_num [gluingWhite])) (B.map toGluingWhite n), ?_⟩)).symm
    exact K.white_incl isWhite_gluingWhite hsK _ _ _
  obtain ⟨ρ, hρ, hρT⟩ := exists_rep_commutant_tensor hT' Bs Ws fun a ha b hb =>
    ⟨G.product.mapFirst G.product a (hright a ha) ∘L
        G.product.mapSecond G.product b (hleft b hb),
      fun k => ContinuousLinearMap.ext fun v => hab a ha b hb _ _ k v⟩
  refine ⟨ν, T', ρ, hT', hab, hρ, hρT, fun Op hOp => ?_⟩
  -- the range
  have hX : ∀ g ∈ V.twoArcs Jl Jr hl hr, ∀ p q,
      (T p).adjoint ∘L g ∘L T q ∈ IsNormalMap.range ρ hρ := fun g hg p q => by
    obtain ⟨g', hg', hgS⟩ := hΦ g hg
    have hc : g' ∈ (spatialTensor (V.algebra J₁ hJ₁) (V.algebra J₂ hJ₂)).commutant := by
      rw [commutant_spatialTensor, hcomm₁, hcomm₂]
      exact hg'
    have hZ : (W p).adjoint ∘L g' ∘L W q ∈ (spatialTensor Bs Ws).commutant := by
      refine adjoint_comp_comp_mem_commutant_tensor hc (fun z hz => ?_) fun z hz => ?_
      · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hz
        refine ⟨_, V.act_mem_algebra J₁ hJ₁ (B.map (Interval.affine sH J₁) x), ?_, ?_⟩
        · rw [← map_star, ← map_star, ← B.map_star]
          exact HilbertTensor.ext fun u v => by simp [W, hα₁]
        · exact HilbertTensor.ext fun u v => by simp [W, hα₁]
      · obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hz
        refine ⟨_, V.act_mem_algebra J₂ hJ₂ (B.map (Interval.affine sK J₂) x), ?_, ?_⟩
        · rw [← map_star, ← map_star, ← B.map_star]
          exact HilbertTensor.ext fun u v => by simp [W, hβ₁]
        · exact HilbertTensor.ext fun u v => by simp [W, hβ₁]
    refine IsNormalMap.mem_range.2 ⟨⟨_, hZ⟩, ContinuousLinearMap.ext fun v => hT'.ext fun k => ?_⟩
    rw [hρT]
    refine hW.ext fun r => ?_
    show W r ((W p).adjoint (g' (W q (T' k v)))) = W r (T' k ((T p).adjoint (g (T q v))))
    rw [hWT' r k, hWT' q k, ← hgS]
    have h := hWent 1 (one_mem _) 1 (one_mem _) r p k (g (T q v))
    rw [HilbertTensor.map_one, one_apply_eq_self] at h
    rw [h]
    refine congrArg (S k) ?_
    exact (hf 1 h1a 1 h1b r p (g (T q v))).symm.trans
      (congrArg (T r) (mapFirst_mapSecond_one G h1a h1b _))
  exact IsNormalMap.mem_range.1 (hT.mem_of_entries (IsNormalMap.range ρ hρ)
    (S := (V.twoArcs Jl Jr hl hr : Set (V.space →L[ℂ] V.space))) hX hOp)

end FieldTheoryResults.ConformalNets

end
