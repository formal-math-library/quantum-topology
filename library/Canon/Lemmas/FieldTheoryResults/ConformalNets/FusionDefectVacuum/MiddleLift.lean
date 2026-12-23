/-
The middle algebra of the vacuum circle on a fusion of two sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionDefectVacuum.Model
import Canon.Lemmas.ConformalNet.Dual.CircleIndex

/-!
# The middle algebra of the vacuum circle on a fusion

Along the resolution of a fusion on the vacuum circle of the middle net the entries of the identity
are products of operators of two opposite arcs, one for each factor, by Haag duality. So the
commutant of the two arcs acts normally on the fusion, and its operators from black intervals of
the first factor and from white ones of the second act as those intervals do.

## Main results

* `FieldTheoryResults.ConformalNets.exists_middle_lift`: the representation of the commutant.
-/

open Set VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A B C : Net} {D D' : BicolouredNet A B} {E E' : BicolouredNet B C} {V : B.CircleRep}

/-- **Entries lie in the opposite arc.** A family carrying a representation of an interval to the
action of an arc has all its entries in the complementary arc. -/
theorem entry_mem_algebra (hB : B.IsConformal) (hV : V.IsVacuum) {X : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] {L L' K : Interval}
    (hL' : L'.hi - L'.lo < 4) (hK : K.hi - K.lo < 4) (h₁ : K.lo = L'.hi) (h₂ : K.hi = L'.lo + 4)
    {π : (B.alg L).Elements →⋆ₐ[ℂ] (X →L[ℂ] X)} {T T' : X →L[ℂ] V.space}
    (hT : ∀ x v, T (π x v) = V.act L' hL' (B.map (Interval.affine L L') x) (T v))
    (hT' : ∀ x v, T' (π x v) = V.act L' hL' (B.map (Interval.affine L L') x) (T' v)) :
    T ∘L T'.adjoint ∈ V.algebra K hK := by
  rw [← hV.commutant_algebra hB hL' hK h₁ h₂]
  refine mem_commutant_iff.2 fun g hg => ?_
  obtain ⟨z, rfl⟩ := IsNormalMap.mem_range.1 hg
  obtain ⟨x, rfl⟩ : ∃ x, B.map (Interval.affine L L') x = z :=
    ⟨B.map (Interval.affine L' L) z, by
      rw [← B.map_comp, Interval.affine_comp_affine_self, B.map_id]⟩
  refine ContinuousLinearMap.ext fun v => ?_
  show V.act L' hL' (B.map (Interval.affine L L') x) (T (T'.adjoint v)) =
    T (T'.adjoint (V.act L' hL' (B.map (Interval.affine L L') x) v))
  rw [← hT]
  refine congrArg T (ext_inner_right ℂ fun w => ?_)
  rw [ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ContinuousLinearMap.adjoint_inner_left,
    hT', show B.map (Interval.affine L L') (star x) = star (B.map (Interval.affine L L') x) from
      map_star (B.mapHom _ (Interval.isPreserving_affine L L')) x,
    map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- **The middle algebra on a fusion.** Along a resolution of a fusion on the vacuum circle of the
middle net the commutant of two opposite arcs acts normally, extending the actions of the black
intervals of the first factor and of the white ones of the second that avoid both arcs. -/
theorem exists_middle_lift (hB : B.IsConformal) (hV : V.IsVacuum) {H : Sector D D'}
    {K : Sector E E'} (G : Sector.Gluing H K) {α β : Type} {Tα : α → (H.space →L[ℂ] V.space)}
    {Tβ : β → (K.space →L[ℂ] V.space)} {T : α × β → (G.space →L[ℂ] V.space)}
    (hT : IsResolution T)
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
    {Jc Jr : Interval} (hc : Jc.hi - Jc.lo < 4) (hr : Jr.hi - Jr.lo < 4)
    (hc₀ : Jc.lo = -(5 / 8)) (hc₁ : Jc.hi = 3 / 4) (hr₀ : Jr.lo = 5 / 4) (hr₁ : Jr.hi = 21 / 8) :
    ∃ Γ : (V.twoArcs Jc Jr hc hr).commutant.toStarSubalgebra →⋆ₐ[ℂ] (G.space →L[ℂ] G.space),
      IsNormalMap (fun y => Γ y) ∧
      (∀ y p v, T p (Γ y v) = (y : V.space →L[ℂ] V.space) (T p v)) ∧
      (∀ (J J' : Interval) (hJ : J.IsBlack) (hJ' : J'.hi - J'.lo < 4),
        (1 / 6 ≤ J.lo ∧ J.hi ≤ 1 / 3 ∨ 5 / 3 ≤ J.lo ∧ J.hi ≤ 23 / 12) →
        J'.lo = (3 * J.lo + 1) / 2 → J'.hi = (3 * J.hi + 1) / 2 → ∀ x ha
          (y : (V.twoArcs Jc Jr hc hr).commutant.toStarSubalgebra),
          (y : V.space →L[ℂ] V.space) = V.act J' hJ' (B.map (Interval.affine J J') x) →
            Γ y = G.product.mapFirst G.product (H.black J hJ x) ha) ∧
      ∀ (J J' : Interval) (hJ : J.IsWhite) (hJ' : J'.hi - J'.lo < 4),
        (-(1 / 3) ≤ J.lo ∧ J.hi ≤ -(1 / 6) ∧ J'.lo = 3 * (J.lo + 1) / 2 ∧
            J'.hi = 3 * (J.hi + 1) / 2 ∨
          -(23 / 12) ≤ J.lo ∧ J.hi ≤ -(5 / 3) ∧ J'.lo = 3 * (J.lo + 1) / 2 + 4 ∧
            J'.hi = 3 * (J.hi + 1) / 2 + 4) → ∀ x hb
          (y : (V.twoArcs Jc Jr hc hr).commutant.toStarSubalgebra),
          (y : V.space →L[ℂ] V.space) = V.act J' hJ' (B.map (Interval.affine J J') x) →
            Γ y = G.product.mapSecond G.product (K.white J hJ x) hb := by
  -- the entries of both factors lie in the two arcs
  let La : Interval := ⟨1 / 6, 23 / 12, by norm_num⟩
  let La' : Interval := ⟨3 / 4, 27 / 8, by norm_num⟩
  let Kc : Interval := ⟨27 / 8, 19 / 4, by norm_num⟩
  have hKc : Kc.hi - Kc.lo < 4 := by norm_num [Kc]
  have hLa' : La'.hi - La'.lo < 4 := by norm_num [La']
  let Lb : Interval := ⟨-(23 / 12), -(1 / 6), by norm_num⟩
  let Lb' : Interval := ⟨-(11 / 8), 5 / 4, by norm_num⟩
  have hLb' : Lb'.hi - Lb'.lo < 4 := by norm_num [Lb']
  have hea : ∀ i j, Tα i ∘L (Tα j).adjoint ∈ V.algebra Jc hc := fun i j => by
    rw [← Net.CircleRep.algebra_translate (C := V) hc hKc (by norm_num [Kc, hc₀])
      (by norm_num [Kc, hc₁])]
    exact entry_mem_algebra hB hV hLa' hKc (by norm_num [La', Kc]) (by norm_num [La', Kc])
      (π := H.black La ⟨by norm_num [La], by norm_num [La]⟩)
      (hα La La' _ hLa' le_rfl le_rfl (by norm_num [La, La']) (by norm_num [La, La']) i)
      (hα La La' _ hLa' le_rfl le_rfl (by norm_num [La, La']) (by norm_num [La, La']) j)
  have heb : ∀ i j, Tβ i ∘L (Tβ j).adjoint ∈ V.algebra Jr hr := fun i j =>
    entry_mem_algebra hB hV hLb' hr (by norm_num [Lb', hr₀]) (by norm_num [Lb', hr₁])
      (π := K.white Lb ⟨by norm_num [Lb], by norm_num [Lb]⟩)
      (hβ Lb Lb' _ hLb' le_rfl le_rfl (by norm_num [Lb, Lb']) (by norm_num [Lb, Lb']) i)
      (hβ Lb Lb' _ hLb' le_rfl le_rfl (by norm_num [Lb, Lb']) (by norm_num [Lb, Lb']) j)
  have hone₁ : ∀ ha, G.product.mapFirst G.product (1 : H.space →L[ℂ] H.space) ha = 1 :=
    G.product.mapFirst_one
  have hone₂ : ∀ hb, G.product.mapSecond G.product (1 : K.space →L[ℂ] K.space) hb = 1 :=
    fun hb => G.product.ext_tmul fun ξ η =>
      (RelativeTensorProduct.mapSecond_tmul _ _ _ _ ξ η).trans rfl
  -- the entries of the identity
  have hent : ∀ p q v, T p ((T q).adjoint v) =
      Tα p.1 ((Tα q.1).adjoint (Tβ p.2 ((Tβ q.2).adjoint v))) := fun p q v => by
    refine Eq.trans ?_ (hf 1 (fun y => rfl) 1 (fun n => rfl) p q v)
    erw [hone₁, hone₂]
    rfl
  let Q := (V.twoArcs Jc Jr hc hr).commutant
  have hQ : ∀ y : Q.toStarSubalgebra, ∀ g ∈ (V.algebra Jc hc : Set (V.space →L[ℂ] V.space)) ∪
      V.algebra Jr hr, ∀ w, (y : V.space →L[ℂ] V.space) (g w) = g ((y : V.space →L[ℂ] V.space) w) :=
    fun y g hg w => (DFunLike.congr_fun
      (mem_commutant_iff.1 y.2 g (subset_generated _ hg)) w).symm
  have hlift : ∀ y : Q.toStarSubalgebra, ∃ a : G.space →L[ℂ] G.space,
      ∀ p v, T p (a v) = (y : V.space →L[ℂ] V.space) (T p v) := fun y => by
    refine hT.exists_lift fun p q v => ?_
    rw [hent, hent]
    exact (hQ y _ (Or.inl (hea p.1 q.1)) _).trans
      (congrArg _ (hQ y _ (Or.inr (heb p.2 q.2)) v))
  choose lift hliftT using hlift
  obtain ⟨Γ, hΓ, hΓT⟩ := hT.exists_rep (Q := Q) (S := (Q : Set (V.space →L[ℂ] V.space)))
    (fun z hz => subset_generated _ hz) Q.toStarSubalgebra.subtype (isNormalMap_subtype _)
    fun s hs => ⟨⟨s, hs⟩, rfl, lift ⟨s, hs⟩, lift (star ⟨s, hs⟩),
      fun p => ContinuousLinearMap.ext fun v => hliftT _ p v,
      fun p => ContinuousLinearMap.ext fun v => hliftT _ p v⟩
  have hΓy : ∀ y, Γ y = lift y := fun y =>
    hΓT y _ fun p => ContinuousLinearMap.ext fun v => hliftT y p v
  -- operators with the entries of `y` are its image
  have key : ∀ (y : Q.toStarSubalgebra) (a : G.space →L[ℂ] G.space),
      (∀ p q v, T p (a ((T q).adjoint v)) = (y : V.space →L[ℂ] V.space) (T p ((T q).adjoint v))) →
        Γ y = a := fun y a h =>
    hΓT y a fun p => hT.hom_ext fun q => ContinuousLinearMap.ext fun v => h p q v
  refine ⟨Γ, hΓ, fun y p v => by rw [hΓy, hliftT], fun J J' hJ hJ' hpos hlo hhi x ha y hy =>
    key y _ fun p q v => ?_, fun J J' hJ hJ' hpos x hb y hy => key y _ fun p q v => ?_⟩
  · have h₁ : 1 / 6 ≤ J.lo ∧ J.hi ≤ 23 / 12 := by
      rcases hpos with ⟨h, h'⟩ | ⟨h, h'⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hent]
    refine Eq.trans ?_ ((hf (H.black J hJ x) ha 1 (fun n => rfl) p q v).trans ?_)
    · erw [hone₂]
      rfl
    · rw [hy]
      exact hα J J' hJ hJ' h₁.1 h₁.2 hlo hhi _ x _
  · rw [hent]
    refine Eq.trans ?_ ((hf 1 (fun y => rfl) (K.white J hJ x) hb p q v).trans ?_)
    · erw [hone₁]
      rfl
    · show Tα p.1 ((Tα q.1).adjoint (Tβ p.2 (K.white J hJ x ((Tβ q.2).adjoint v)))) = _
      refine Eq.trans ?_ (hQ y _ (Or.inl (hea p.1 q.1)) _).symm
      show Tα p.1 ((Tα q.1).adjoint _) = Tα p.1 ((Tα q.1).adjoint _)
      refine congrArg _ (congrArg _ ?_)
      rw [hy]
      rcases hpos with ⟨h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, h₃, h₄⟩
      · exact hβ J J' hJ hJ' (by linarith) h₂ h₃ h₄ _ x _
      · let J₀ : Interval :=
          ⟨3 * (J.lo + 1) / 2, 3 * (J.hi + 1) / 2, by linarith [J.lt]⟩
        have hJ₀ : J₀.hi - J₀.lo < 4 := by
          show 3 * (J.hi + 1) / 2 - 3 * (J.lo + 1) / 2 < 4
          linarith
        rw [V.act_map_eq_add_four hJ₀ hJ' (Interval.affine J J₀) (Interval.affine J J') fun t => by
          rw [Interval.coe_affine_apply, Interval.coe_affine_apply]
          show J'.lo + _ = 3 * (J.lo + 1) / 2 + _ + 4
          rw [h₃, h₄]
          simp only [J₀]
          ring]
        exact hβ J J₀ hJ hJ₀ h₁ (by linarith) rfl rfl _ x _

end FieldTheoryResults.ConformalNets

end
