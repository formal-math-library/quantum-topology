import Canon.InfinityCat.CompositeAlgebra.OperadicExtension
import Canon.Lemmas.ComparisonTheorems.CompositeAlgebra.UnderlyingPushforward
import Canon.Lemmas.InfinityCat.CoCartesianSectionsCone
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The pushforward of a sum is a tensor product

Let `r : D ⟶ N(Δᵒᵖ)` be a monoidal infinity-category.  A sum `H = F ⊕ G` of diagrams in `D` cuts the
place of each object of `H` in two.  So an active pushforward of `H` to the fibre over `[1]` goes
through the fibre over `[2]`, where its two coordinates are the pushforwards of `F` and of `G`, and
it is their tensor product.

## Main results

* `ComparisonTheorems.CompositeAlgebra.exists_pair_of_isSum`
* `ComparisonTheorems.CompositeAlgebra.areNaturallyEquivalent_of_isSum`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace ComparisonTheorems.CompositeAlgebra

open InfinityCat

/-- Two composable transformations with coCartesian components have a composite with coCartesian
components. -/
theorem exists_coCartesian_comp {L X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}
    (hq : InnerFibration q) {a b : L ⊗ Δ[1] ⟶ X} (hab : ι₁ ≫ a = ι₀ ≫ b)
    (ha : ∀ l, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ a)))
    (hb : ∀ l, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ b))) :
    ∃ c : L ⊗ Δ[1] ⟶ X, ι₀ ≫ c = ι₀ ≫ a ∧ ι₁ ≫ c = ι₁ ≫ b ∧
      (∀ l, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c))) ∧
        ∀ l, ∃ σ : S _⦋2⦌,
          S.δ 2 σ = q.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ a)) ∧
            S.δ 0 σ = q.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ b)) ∧
              S.δ 1 σ = q.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c)) := by
  obtain ⟨π, h₂, h₀, -⟩ := exists_prism_over (q := terminal.from S) (a ≫ q) (b ≫ q)
    (by rw [← Category.assoc, hab, Category.assoc]) (terminal.from _) (terminal.hom_ext _ _)
      (terminal.hom_ext _ _)
  obtain ⟨c, hc, hc₀, hc₁, hcc⟩ := exists_composite_over hq a b hab π h₂ h₀ ha hb
  refine ⟨c, hc₀, hc₁, hcc, fun l => ⟨SSet.yonedaEquiv (lift (const l) (𝟙 Δ[2]) ≫ π), ?_⟩⟩
  have face : ∀ (i : Fin 3) (e : L ⊗ Δ[1] ⟶ X), L ◁ stdSimplex.δ i ≫ π = e ≫ q →
      S.δ i (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[2]) ≫ π)) =
        q.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ e)) := fun i e h => by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, ← h,
      reassoc_of% (lift_const_comp_whiskerLeft_δ l i), stdSimplex.yonedaEquiv_δ_comp]
  exact ⟨face 2 a h₂, face 0 b h₀, face 1 c hc.symm⟩

variable {D L : SSet.{u}} {r : D ⟶ NDelta.{u} 1}

/-- If the components of a transformation `h` to a diagram of active edges send the last elements to
`i`, then the edges of the first diagram send the values of `i` to each other. -/
theorem sends_of_transformation {h : L ⊗ Δ[1] ⟶ NDelta.{u} 1} {i : L _⦋0⦌ → ℕ}
    (h₁ : ∀ y, NDelta.IsActiveEdge ((ι₁ ≫ h).app _ y))
    (hi : ∀ l, Sends (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ h))
      (size ((ι₁ ≫ h).app _ l)) (i l)) (y : L _⦋1⦌) :
    Sends ((ι₀ ≫ h).app _ y) (i (L.δ 0 y)) (i (L.δ 1 y)) := by
  have hc := fun l => component_eq_app_σ h l
  have lower := Sends.comp (σ := h.app _ (cylinderLower y)) (i := size ((ι₁ ≫ h).app _ (L.δ 0 y)))
    (j := size ((ι₁ ≫ h).app _ (L.δ 1 y))) (m := i (L.δ 1 y)) (by
      rw [← δ_naturality_apply, δ_zero_cylinderLower]
      have := sends_size (h₁ y)
      rwa [← δ_naturality_apply, ← δ_naturality_apply] at this) (by
      rw [← δ_naturality_apply, δ_two_cylinderLower, ← hc]
      exact hi _)
  obtain ⟨j, hj⟩ := exists_sends (e := (ι₀ ≫ h).app _ y) (i := i (L.δ 0 y)) (by
    rw [← δ_naturality_apply, ← δ_one_component]
    exact (hi _).le)
  have upper := Sends.comp (σ := h.app _ (cylinderUpper y)) (i := size ((ι₁ ≫ h).app _ (L.δ 0 y)))
    (j := i (L.δ 0 y)) (m := j) (by
      rw [← δ_naturality_apply, δ_zero_cylinderUpper, ← hc]
      exact hi _) (by
      rw [← δ_naturality_apply, δ_two_cylinderUpper]
      exact hj)
  rw [← δ_naturality_apply, δ_one_cylinderUpper] at upper
  rw [← δ_naturality_apply, δ_one_cylinderLower] at lower
  rwa [lower.unique upper]

/-- Two transformations with coCartesian components from a diagram to the fibre over `[1]` have
equivalent ends if their maps have the same values. -/
theorem areNaturallyEquivalent_of_sends (hr : IsCoCartesianFibration r) {g g' : L ⊗ Δ[1] ⟶ D}
    {E E' : L ⟶ (deltaUnderlying 1 r : SSet.{u})} (h₀ : ι₀ ≫ g = ι₀ ≫ g')
    (h₁ : ι₁ ≫ g = E ≫ (deltaUnderlying 1 r).ι) (h₁' : ι₁ ≫ g' = E' ≫ (deltaUnderlying 1 r).ι)
    (hg : ∀ l, IsCoCartesianEdge r (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g)))
    (hg' : ∀ l, IsCoCartesianEdge r (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g')))
    (hgg' : ∀ l, ∃ i j, Sends (r.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g))) 0 i ∧
      Sends (r.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g'))) 0 i ∧
      Sends (r.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g))) 1 j ∧
      Sends (r.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g'))) 1 j) :
    AreNaturallyEquivalent E E' := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : (NDelta.{u} 1).IsStrictSegal := inferInstanceAs (nerve _).IsStrictSegal
  have hend : ∀ {g : L ⊗ Δ[1] ⟶ D} {E : L ⟶ (deltaUnderlying 1 r : SSet.{u})},
      ι₁ ≫ g = E ≫ (deltaUnderlying 1 r).ι → ι₁ ≫ g ≫ r = const (NDelta.corolla 1) :=
    fun h => by rw [← Category.assoc, h, Category.assoc, fibre_ι_comp, comp_const]
  have hb : g ≫ r = g' ≫ r := by
    refine cylinder_hom_ext (by rw [← Category.assoc, h₀, Category.assoc])
      ((hend h₁).trans (hend h₁').symm) fun l => ?_
    have e : ∀ g : L ⊗ Δ[1] ⟶ D, SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g ≫ r) =
        r.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g)) := fun g => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
    obtain ⟨i, j, hi, hi', hj, hj'⟩ := hgg' l
    rw [← component_eq_app_σ, ← component_eq_app_σ, e, e]
    refine edge_ext ?_ ?_ ?_ hi hi' hj hj'
    · rw [← e, ← e, δ_one_component, δ_one_component, ← Category.assoc, h₀, Category.assoc]
    · rw [← e, δ_zero_component, hend h₁, SSet.const_app_vertex]
    · rw [← e, δ_zero_component, hend h₁', SSet.const_app_vertex]
  exact exists_invertibleTransformation_of_comp_eq hr hg hg' h₀ hb h₁ h₁'

/-- The values of two edges that cut their start in two. -/
theorem IsCut.exists_sends {e e' : (NDelta.{u} 1) _⦋1⦌} (h : IsCut e e') :
    ∃ i, Sends e 0 0 ∧ Sends e (size ((NDelta.{u} 1).δ 0 e)) i ∧ Sends e' 0 i ∧
      Sends e' (size ((NDelta.{u} 1).δ 0 e')) (size ((NDelta.{u} 1).δ 1 e')) :=
  ⟨_, ⟨0, rfl, congrArg Fin.val h.2.2.2.1⟩, ⟨Fin.last _, rfl, h.2.2.2.2.1⟩, ⟨0, rfl, rfl⟩,
    ⟨Fin.last _, rfl, congrArg Fin.val h.2.2.2.2.2⟩⟩

/-- The sum of two diagrams comes from a diagram over `[2]`. -/
theorem exists_pair_of_isSum (hr : IsCoCartesianFibration r) {F G H : L ⟶ D}
    (hF : ∀ y, NDelta.IsActiveEdge ((F ≫ r).app _ y))
    (hH : ∀ y, NDelta.IsActiveEdge ((H ≫ r).app _ y)) (hs : IsSum r F G H)
    {F' G' H' : L ⟶ (deltaUnderlying 1 r : SSet.{u})} (hF' : IsUnderlyingPushforward r F F')
    (hG' : IsUnderlyingPushforward r G G') (hH' : IsUnderlyingPushforward r H H') :
    ∃ Z : L ⟶ (fibre r (NDelta.pt DeltaN.two) : SSet.{u}),
      (∀ T, IsAssociatedFunctor r (NDelta.cellEdge DeltaN.two fun _ => 0) T →
        AreNaturallyEquivalent (Z ≫ T) F') ∧
      (∀ T, IsAssociatedFunctor r (NDelta.cellEdge DeltaN.two fun _ => 1) T →
        AreNaturallyEquivalent (Z ≫ T) G') ∧
      ∀ T, IsAssociatedFunctor r NDelta.mulEdge T → AreNaturallyEquivalent (Z ≫ T) H' := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  obtain ⟨a, b, a₀, rfl, b₀, rfl, hab⟩ := hs
  choose i hi using fun l => (hab l).2.2.exists_sends
  have comp_eq : ∀ (g : L ⊗ Δ[1] ⟶ D) (l : L _⦋0⦌),
      SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g ≫ r) =
        r.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g)) := fun g l => by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  obtain ⟨c, c₀, c₁, hc⟩ := exists_cut_cylinder (H ≫ r) hH i
    (fun l => by
      have h := (hi l).2.1.le
      rw [component, ← comp_eq, δ_one_component, ← Category.assoc, a₀] at h
      exact h)
    (fun y => by
      have h := sends_of_transformation (h := a ≫ r) (i := i)
        (fun y => by rw [← Category.assoc]; exact hF y) (fun l => by
          have h := (hi l).2.1
          rw [component, ← comp_eq, δ_zero_component] at h
          exact h) y
      rwa [← Category.assoc, a₀] at h)
  obtain ⟨d, hdr, d₀, hd⟩ := hr.exists_coCartesian_homotopy H c c₀
  have hZ : (ι₁ ≫ d) ≫ r = const (NDelta.pt DeltaN.two) := by rw [Category.assoc, hdr, c₁]
  let Z : L ⟶ (fibre r (NDelta.pt DeltaN.two) : SSet.{u}) :=
    Subcomplex.lift (ι₁ ≫ d) (range_le_fibre r _ _ hZ)
  have hZι : Z ≫ (fibre r (NDelta.pt DeltaN.two)).ι = ι₁ ≫ d := Subcomplex.lift_ι _ _
  have key : ∀ {ε : Edge (NDelta.pt.{u} DeltaN.two) (NDelta.corolla 1)}
      {T : (fibre r (NDelta.pt DeltaN.two) : SSet.{u}) ⟶ deltaUnderlying 1 r}
      (_ : IsAssociatedFunctor r ε T) {u v : ℕ} (_ : Sends ε.edge 0 u) (_ : Sends ε.edge 1 v)
      {E : L ⟶ (deltaUnderlying 1 r : SSet.{u})} {g : L ⊗ Δ[1] ⟶ D} (_ : ι₀ ≫ g = H)
      (_ : ι₁ ≫ g = E ≫ (deltaUnderlying 1 r).ι)
      (_ : ∀ l, IsCoCartesianEdge r (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g)))
      (_ : ∀ l, ∃ i j, Sends (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c)) u i ∧
        Sends (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c)) v j ∧
        Sends (r.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g))) 0 i ∧
        Sends (r.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g))) 1 j),
      AreNaturallyEquivalent (Z ≫ T) E := by
    intro ε T hT u v hu hv E g g₀ g₁ hg hgc
    obtain ⟨τ, ⟨hτr, hτ⟩, τ₀, τ₁⟩ := hT
    obtain ⟨w, w₀, w₁, hw, hσ⟩ := exists_coCartesian_comp hr.1 (a := d) (b := Z ▷ Δ[1] ≫ τ)
      (by rw [ι₀_comp_assoc, τ₀, hZι]) hd (fun l => by
        rw [lift_whiskerRight_assoc, const_comp]
        exact hτ _)
    refine areNaturallyEquivalent_of_sends hr (w₀.trans (d₀.trans g₀.symm))
      (w₁.trans (by rw [ι₁_comp_assoc, τ₁, Category.assoc])) g₁ hw hg fun l => ?_
    obtain ⟨i, j, hi, hj, hi', hj'⟩ := hgc l
    obtain ⟨σ, σ₂, σ₀, σ₁⟩ := hσ l
    have hε : r.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ Z ▷ Δ[1] ≫ τ)) = ε.edge := by
      rw [← comp_eq, Category.assoc, hτr, lift_whiskerRight_assoc, lift_snd_assoc,
        Category.id_comp, Equiv.apply_symm_apply]
    rw [← comp_eq, hdr] at σ₂
    rw [hε] at σ₀
    rw [← σ₁]
    exact ⟨i, j, .comp (σ₀.symm ▸ hu) (σ₂.symm ▸ hi), hi', .comp (σ₀.symm ▸ hv) (σ₂.symm ▸ hj),
      hj'⟩
  have last : ∀ {g : L ⊗ Δ[1] ⟶ D} {E : L ⟶ (deltaUnderlying 1 r : SSet.{u})}
      (_ : IsActivePushforward r g) (_ : ι₁ ≫ g = E ≫ (deltaUnderlying 1 r).ι) (l : L _⦋0⦌),
      Sends (r.app _ (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ g))) 1
        (size ((ι₀ ≫ g ≫ r).app _ l)) := fun {g E} hg g₁ l => by
    have h := sends_size (hg l).2
    rw [← comp_eq, δ_zero_component, δ_one_component, ← Category.assoc ι₁, g₁, Category.assoc,
      fibre_ι_comp, comp_const, SSet.const_app_vertex, comp_eq] at h
    exact h
  have side : ∀ {a : L ⊗ Δ[1] ⟶ D} (_ : ι₀ ≫ a = H)
      (_ : ∀ l, IsCoCartesianEdge r (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ a)))
      {E : L ⟶ (deltaUnderlying 1 r : SSet.{u})} (_ : IsUnderlyingPushforward r (ι₁ ≫ a) E)
      {ε : Edge (NDelta.pt.{u} DeltaN.two) (NDelta.corolla 1)}
      {T : (fibre r (NDelta.pt DeltaN.two) : SSet.{u}) ⟶ deltaUnderlying 1 r}
      (_ : IsAssociatedFunctor r ε T) {u v : ℕ} (_ : Sends ε.edge 0 u) (_ : Sends ε.edge 1 v)
      (_ : ∀ l, ∃ i j, Sends (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c)) u i ∧
        Sends (SSet.yonedaEquiv (lift (const l) (𝟙 Δ[1]) ≫ c)) v j ∧
        Sends (r.app _ (component a l)) 0 i ∧
        Sends (r.app _ (component a l)) (size ((NDelta.{u} 1).δ 0 (r.app _ (component a l)))) j),
      AreNaturallyEquivalent (Z ≫ T) E := by
    rintro a a₀ ha E ⟨g, hg, g₀, g₁⟩ ε T hT u v hu hv hac
    obtain ⟨w, w₀, w₁, hw, hσ⟩ := exists_coCartesian_comp hr.1 g₀.symm ha fun l => (hg l).1
    refine key hT hu hv (w₀.trans a₀) (w₁.trans g₁) hw fun l => ?_
    obtain ⟨σ, σ₂, σ₀, σ₁⟩ := hσ l
    obtain ⟨i, j, hi, hj, hi', hj'⟩ := hac l
    rw [← σ₁]
    refine ⟨i, j, hi, hj, .comp (σ₀.symm ▸ sends_zero (hg l).2) (σ₂.symm ▸ hi'),
      .comp (σ₀.symm ▸ last hg g₁ l) (σ₂.symm ▸ ?_)⟩
    rw [component, ← comp_eq, δ_zero_component, comp_eq] at hj'
    rw [← Category.assoc ι₀, g₀, Category.assoc]
    exact hj'
  refine ⟨Z, fun T hT => ?_, fun T hT => ?_, fun T hT => ?_⟩
  · exact side a₀ (fun l => (hab l).1) hF' hT ⟨(0 : Fin 2), rfl, rfl⟩ ⟨(1 : Fin 2), rfl, rfl⟩
      fun l => ⟨0, i l, (hc l).1, (hc l).2.1, (hi l).1, (hi l).2.1⟩
  · refine side b₀ (fun l => (hab l).2.1) hG' hT ⟨(0 : Fin 2), rfl, rfl⟩ ⟨(1 : Fin 2), rfl, rfl⟩
      fun l => ⟨i l, _, (hc l).2.1, (hc l).2.2, (hi l).2.2.1, ?_⟩
    have e : (NDelta.{u} 1).δ 1 (r.app _ (component b l)) = (H ≫ r).app _ l := by
      rw [component, ← comp_eq, δ_one_component, ← Category.assoc, b₀]
    exact e ▸ (hi l).2.2.2
  · obtain ⟨g, hg, g₀, g₁⟩ := hH'
    refine key hT (u := 0) (v := 2) ⟨(0 : Fin 2), rfl, rfl⟩ ⟨(1 : Fin 2), rfl, rfl⟩ g₀ g₁
      (fun l => (hg l).1) fun l => ?_
    refine ⟨0, size ((H ≫ r).app _ l), (hc l).1, (hc l).2.2, sends_zero (hg l).2, ?_⟩
    have h := last hg g₁ l
    rwa [← Category.assoc, g₀] at h

/-- **The pushforward of a sum is the tensor product of the pushforwards.** -/
theorem areNaturallyEquivalent_of_isSum (hr : IsDeltaMonoidal 1 r) {F G H : L ⟶ D}
    (hF : ∀ y, NDelta.IsActiveEdge ((F ≫ r).app _ y))
    (hH : ∀ y, NDelta.IsActiveEdge ((H ≫ r).app _ y)) (hs : IsSum r F G H)
    {A B T : (deltaUnderlying 1 r : SSet.{u}) ⟶ deltaUnderlying 1 r} (hT : IsBinaryTensor r A B T)
    {E H' : L ⟶ (deltaUnderlying 1 r : SSet.{u})} (hF' : IsUnderlyingPushforward r F (E ≫ A))
    (hG' : IsUnderlyingPushforward r G (E ≫ B)) (hH' : IsUnderlyingPushforward r H H') :
    AreNaturallyEquivalent (E ≫ T) H' := by
  have hc := hr.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (deltaUnderlying 1 r : SSet.{u}) := quasicategory_fibre r _
  obtain ⟨Z, hZF, hZG, hZH⟩ := exists_pair_of_isSum hc hF hH hs hF' hG' hH'
  obtain ⟨Q, S, N, hQ, hS, rfl, hA, hB⟩ := hT
  obtain ⟨P, hP, hX, -, R, hη, -⟩ := hr.segal DeltaN.two
  have key : AreNaturallyEquivalent (E ≫ N) Z := by
    suffices h : AreNaturallyEquivalent ((E ≫ N) ≫ Pi.lift P) (Z ≫ Pi.lift P) by
      have hN := hη.comp_left (E ≫ N)
      have hZ := hη.comp_left Z
      rw [Category.comp_id, ← Category.assoc] at hN hZ
      exact (hN.trans (h.comp_right R)).trans hZ.symm
    have e : ∀ Y : L ⟶ (fibre r (NDelta.pt DeltaN.two) : SSet.{u}),
        Y ≫ Pi.lift P = Pi.lift fun c => Y ≫ P c := fun Y => Pi.hom_ext _ _ fun c => by
      rw [Category.assoc, Pi.lift_π, Pi.lift_π]
    rw [e, e]
    refine AreNaturallyEquivalent.pi_lift fun c => ?_
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, c = fun _ => i :=
      ⟨c 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
    have h := (IsAssociatedFunctor.areNaturallyEquivalent hc rfl (hP _) (hQ i)).comp_left (E ≫ N)
    refine h.trans ?_
    fin_cases i
    · have := hA.comp_left E
      rw [← Category.assoc] at this
      exact this.trans (hZF _ (hP _)).symm
    · have := hB.comp_left E
      rw [← Category.assoc] at this
      exact this.trans (hZG _ (hP _)).symm
  rw [← Category.assoc]
  exact (key.comp_right S).trans (hZH S hS)

end ComparisonTheorems.CompositeAlgebra
