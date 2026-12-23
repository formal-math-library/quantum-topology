import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs


noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace AverageMaps


section Quot
variable {G G' T : Type} [AddCommGroup G] [AddCommGroup G']

lemma out_mk {H : AddSubgroup G} (F : G → ℂ) (hF : ∀ ρ, ∀ c ∈ H, F (ρ + c) = F ρ) (ρ : G) :
    F (Quotient.out (ρ : G ⧸ H)) = F ρ := by
  obtain ⟨c, hc⟩ := QuotientAddGroup.mk_out_eq_add H ρ
  rw [hc]
  exact hF ρ c c.2

lemma finsum_out {H : AddSubgroup G} (E : G ⧸ H ≃ T) (F : G → ℂ) (Φ : T → ℂ)
    (hE : ∀ ρ, F ρ = Φ (E ρ)) : ∑ᶠ x : G ⧸ H, F (Quotient.out x) = ∑ᶠ t, Φ t := by
  rw [← finsum_comp_equiv E]
  refine finsum_congr fun x => ?_
  rw [hE, QuotientAddGroup.out_eq']

lemma finsum_congr_equiv {H : AddSubgroup G} {H' : AddSubgroup G'} (Λ : G' ≃+ G)
    (hΛ : H'.map Λ = H) (F : G → ℂ) (hF : ∀ ρ, ∀ c ∈ H, F (ρ + c) = F ρ) :
    ∑ᶠ x : G' ⧸ H', F (Λ (Quotient.out x)) = ∑ᶠ x : G ⧸ H, F (Quotient.out x) :=
  finsum_out (QuotientAddGroup.congr H' H Λ hΛ).toEquiv (fun ρ => F (Λ ρ))
    (fun x => F (Quotient.out x)) fun ρ => (out_mk F hF (Λ ρ)).symm

end Quot


section Homeo
variable {A : Type} [AddCommGroup A] {X X' X₁ X₂ : Type} [TopologicalSpace X]
  [TopologicalSpace X'] [TopologicalSpace X₁] [TopologicalSpace X₂]

lemma homC_comp_symm (h : X ≃ₜ X') : (homC h).comp (homC h.symm) = ContinuousMap.id X' :=
  ContinuousMap.ext fun x => h.apply_symm_apply x

lemma homC_symm_comp (h : X ≃ₜ X') : (homC h.symm).comp (homC h) = ContinuousMap.id X :=
  ContinuousMap.ext fun x => h.symm_apply_apply x

def pullEquiv (h : X ≃ₜ X') : Coc A X' ≃+ Coc A X where
  toFun := pull (homC h)
  invFun := pull (homC h.symm)
  left_inv ρ := by
    show pull ((homC h).comp (homC h.symm)) ρ = ρ
    rw [homC_comp_symm]; rfl
  right_inv ρ := by
    show pull ((homC h.symm).comp (homC h)) ρ = ρ
    rw [homC_symm_comp]; rfl
  map_add' := map_add _

lemma pullEquiv_apply (h : X ≃ₜ X') (ρ : Coc A X') : pullEquiv h ρ = pull (homC h) ρ := rfl

lemma gauge_map (h : X ≃ₜ X') {P : Set X} {P' : Set X'} (hP : h '' P = P') :
    (gauge A P').map (pullEquiv (A := A) h) = gauge A P := by
  ext ρ
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g ∘ h, fun x hx => hg _ (hP ▸ mem_image_of_mem h hx), rfl⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨cob (g ∘ h.symm), ⟨g ∘ h.symm, fun x hx => ?_, rfl⟩, ?_⟩
    · rw [← hP] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simpa using hg y hy
    · show cob ((g ∘ h.symm) ∘ homC h) = cob g
      congr 1
      funext x
      simp [homC]

lemma comp_mem_gam (f : C(X, X')) {P : Set X} {P' : Set X'} (hP : ∀ x ∈ P, f x ∈ P')
    {g : X' → A} (hg : g ∈ Gam A P') : g ∘ f ∈ Gam A P := by
  refine ⟨fun x hx => hg.1 _ (hP x hx), AddMonoidHom.mem_ker.2 ?_⟩
  show pull f (cob g) = 0
  rw [AddMonoidHom.mem_ker.1 hg.2, map_zero]

def gamEquiv (h : X ≃ₜ X') {P : Set X} {P' : Set X'} (hP : h '' P = P') :
    Gam A P' ≃ Gam A P where
  toFun g := ⟨g.1 ∘ homC h, comp_mem_gam (homC h) (fun x hx => hP ▸ ⟨x, hx, rfl⟩) g.2⟩
  invFun g := ⟨g.1 ∘ homC h.symm, comp_mem_gam (homC h.symm) (fun x hx => by
    rw [← hP] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [homC] using hy) g.2⟩
  left_inv g := Subtype.ext (funext fun x => by simp [homC])
  right_inv g := Subtype.ext (funext fun x => by simp [homC])

end Homeo

omit [NeZero n] in
lemma ginv_gauge {Y : ExtendedSurface} {F : Coc (ZMod n) Y.carrier → ℂ} (hF : GInv n Y F) :
    ∀ ρ, ∀ c ∈ gauge (ZMod n) (marks Y), F (ρ + c) = F ρ := by
  rintro ρ _ ⟨g, hg, rfl⟩
  exact hF ρ g fun i => hg _ ⟨i, rfl⟩

lemma maps_marks {Y₁ Y₂ : ExtendedSurface} (h : Y₁.carrier ≃ₜ Y₂.carrier)
    (hp : MapsParam Y₁ Y₂ h) : ∀ x ∈ marks Y₁, h x ∈ marks Y₂ := by
  rintro _ ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := hp i
  exact ⟨j, (hj _).symm⟩

lemma image_marks {Y₁ Y₂ : ExtendedSurface} (h : Y₁.carrier ≃ₜ Y₂.carrier)
    (hp : MapsParam Y₁ Y₂ h) (hq : MapsParam Y₂ Y₁ h.symm) : h '' marks Y₁ = marks Y₂ := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact maps_marks h hp x hx
  · intro y hy
    exact ⟨h.symm y, maps_marks h.symm hq y hy, h.apply_symm_apply y⟩


section Split
variable {A : Type} [AddCommGroup A] {X X₁ X₂ : Type} [TopologicalSpace X]
  [TopologicalSpace X₁] [TopologicalSpace X₂]

def splitEquiv (hs : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) : Coc A X ≃+ Coc A X₁ × Coc A X₂ :=
  AddEquiv.ofBijective ((pull (inlC e)).prod (pull (inrC e)))
    ((hs X₁ X₂).comp (pullEquiv (A := A) e.symm).bijective)

lemma splitEquiv_apply (hs : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) (ρ : Coc A X) :
    splitEquiv hs e ρ = (pull (inlC e) ρ, pull (inrC e) ρ) := rfl

def glue (e : X ≃ₜ X₁ ⊕ X₂) (g₁ : X₁ → A) (g₂ : X₂ → A) : X → A :=
  fun x => Sum.elim g₁ g₂ (e x)

omit [AddCommGroup A] in
lemma glue_inl (e : X ≃ₜ X₁ ⊕ X₂) (g₁ : X₁ → A) (g₂ : X₂ → A) : glue e g₁ g₂ ∘ inlC e = g₁ :=
  funext fun y => by simp [glue, inlC]

omit [AddCommGroup A] in
lemma glue_inr (e : X ≃ₜ X₁ ⊕ X₂) (g₁ : X₁ → A) (g₂ : X₂ → A) : glue e g₁ g₂ ∘ inrC e = g₂ :=
  funext fun y => by simp [glue, inrC]

omit [AddCommGroup A] in
lemma glue_comp (e : X ≃ₜ X₁ ⊕ X₂) (g : X → A) : glue e (g ∘ inlC e) (g ∘ inrC e) = g :=
  funext fun x => by
    show Sum.elim (g ∘ inlC e) (g ∘ inrC e) (e x) = g x
    conv_rhs => rw [← e.symm_apply_apply x]
    generalize e x = s
    cases s <;> rfl

variable {P : Set X} {P₁ : Set X₁} {P₂ : Set X₂}

lemma glue_mem_vanish {e : X ≃ₜ X₁ ⊕ X₂} (hP : ∀ x ∈ P, Sum.elim (· ∈ P₁) (· ∈ P₂) (e x))
    {g₁ : X₁ → A} {g₂ : X₂ → A} (hg₁ : g₁ ∈ vanish A P₁) (hg₂ : g₂ ∈ vanish A P₂) :
    glue e g₁ g₂ ∈ vanish A P := fun x hx => by
  have hx' := hP x hx
  show Sum.elim g₁ g₂ (e x) = 0
  generalize e x = s at hx' ⊢
  cases s with
  | inl y => exact hg₁ y hx'
  | inr y => exact hg₂ y hx'

lemma gauge_split (hs : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) (hP₁ : ∀ x ∈ P₁, inlC e x ∈ P)
    (hP₂ : ∀ x ∈ P₂, inrC e x ∈ P) (hP : ∀ x ∈ P, Sum.elim (· ∈ P₁) (· ∈ P₂) (e x)) :
    (gauge A P).map (splitEquiv hs e) = (gauge A P₁).prod (gauge A P₂) := by
  ext ⟨ρ₁, ρ₂⟩
  rw [AddSubgroup.mem_prod]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hρ⟩
    change (pull (inlC e) (cob g), pull (inrC e) (cob g)) = (ρ₁, ρ₂) at hρ
    rw [Prod.mk.injEq] at hρ
    obtain ⟨rfl, rfl⟩ := hρ
    exact ⟨⟨g ∘ inlC e, fun x hx => hg _ (hP₁ x hx), rfl⟩,
      ⟨g ∘ inrC e, fun x hx => hg _ (hP₂ x hx), rfl⟩⟩
  · rintro ⟨⟨g₁, hg₁, h₁⟩, ⟨g₂, hg₂, h₂⟩⟩
    refine ⟨cob (glue e g₁ g₂), ⟨_, glue_mem_vanish hP hg₁ hg₂, rfl⟩, ?_⟩
    change (pull (inlC e) (cob (glue e g₁ g₂)), pull (inrC e) (cob (glue e g₁ g₂))) = (ρ₁, ρ₂)
    rw [pull_cob, pull_cob, glue_inl, glue_inr]
    exact Prod.ext h₁ h₂

def gamSplit (hs : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) (hP₁ : ∀ x ∈ P₁, inlC e x ∈ P)
    (hP₂ : ∀ x ∈ P₂, inrC e x ∈ P) (hP : ∀ x ∈ P, Sum.elim (· ∈ P₁) (· ∈ P₂) (e x)) :
    Gam A P ≃ Gam A P₁ × Gam A P₂ where
  toFun g := (⟨g.1 ∘ inlC e, comp_mem_gam (inlC e) hP₁ g.2⟩,
    ⟨g.1 ∘ inrC e, comp_mem_gam (inrC e) hP₂ g.2⟩)
  invFun g := ⟨glue e g.1.1 g.2.1, glue_mem_vanish hP g.1.2.1 g.2.2.1,
    AddMonoidHom.mem_ker.2 ((splitEquiv hs e).injective (by
      rw [map_zero, splitEquiv_apply, pull_cob, pull_cob, glue_inl, glue_inr,
        AddMonoidHom.mem_ker.1 g.1.2.2, AddMonoidHom.mem_ker.1 g.2.2.2]
      rfl))⟩
  left_inv g := Subtype.ext (glue_comp e g.1)
  right_inv g := Prod.ext (Subtype.ext (glue_inl e _ _)) (Subtype.ext (glue_inr e _ _))

def bunSplit (hs : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) (hP₁ : ∀ x ∈ P₁, inlC e x ∈ P)
    (hP₂ : ∀ x ∈ P₂, inrC e x ∈ P) (hP : ∀ x ∈ P, Sum.elim (· ∈ P₁) (· ∈ P₂) (e x)) :
    Bun A X P ≃ Bun A X₁ P₁ × Bun A X₂ P₂ :=
  (QuotientAddGroup.congr _ _ (splitEquiv hs e) (gauge_split hs e hP₁ hP₂ hP)).toEquiv.trans
    (QuotientAddGroup.prodEquiv _ _)

lemma bunSplit_mk (hs : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) (hP₁ : ∀ x ∈ P₁, inlC e x ∈ P)
    (hP₂ : ∀ x ∈ P₂, inrC e x ∈ P) (hP : ∀ x ∈ P, Sum.elim (· ∈ P₁) (· ∈ P₂) (e x))
    (ρ : Coc A X) : bunSplit hs e hP₁ hP₂ hP (ρ : Bun A X P) =
      ((pull (inlC e) ρ : Bun A X₁ P₁), (pull (inrC e) ρ : Bun A X₂ P₂)) := rfl

lemma avgP_split (hs : SumSplit A) (e : X ≃ₜ X₁ ⊕ X₂) (hP₁ : ∀ x ∈ P₁, inlC e x ∈ P)
    (hP₂ : ∀ x ∈ P₂, inrC e x ∈ P) (hP : ∀ x ∈ P, Sum.elim (· ∈ P₁) (· ∈ P₂) (e x))
    [Finite (Bun A X₁ P₁)] [Finite (Bun A X₂ P₂)] (F₁ : Coc A X₁ → ℂ) (F₂ : Coc A X₂ → ℂ)
    (hF₁ : ∀ ρ, ∀ c ∈ gauge A P₁, F₁ (ρ + c) = F₁ ρ)
    (hF₂ : ∀ ρ, ∀ c ∈ gauge A P₂, F₂ (ρ + c) = F₂ ρ) :
    avgP P (res (inlC e) F₁ * res (inrC e) F₂) = avgP P₁ F₁ * avgP P₂ F₂ := by
  have := Fintype.ofFinite (Bun A X₁ P₁)
  have := Fintype.ofFinite (Bun A X₂ P₂)
  have key : ∑ᶠ x : Bun A X P, (res (inlC e) F₁ * res (inrC e) F₂) (Quotient.out x) =
      ∑ᶠ t : Bun A X₁ P₁ × Bun A X₂ P₂, F₁ (Quotient.out t.1) * F₂ (Quotient.out t.2) :=
    finsum_out (G := Coc A X) (H := gauge A P) (bunSplit hs e hP₁ hP₂ hP)
      (res (inlC e) F₁ * res (inrC e) F₂)
      (fun t => F₁ (Quotient.out t.1) * F₂ (Quotient.out t.2)) fun ρ => by
        show _ = F₁ (Quotient.out (pull (inlC e) ρ : Bun A X₁ P₁)) *
          F₂ (Quotient.out (pull (inrC e) ρ : Bun A X₂ P₂))
        rw [out_mk F₁ hF₁, out_mk F₂ hF₂]
        rfl
  have hc : Nat.card (Gam A P) = Nat.card (Gam A P₁) * Nat.card (Gam A P₂) := by
    rw [Nat.card_congr (gamSplit hs e hP₁ hP₂ hP), Nat.card_prod]
  unfold avgP
  rw [key, hc, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, Nat.cast_mul, mul_inv]
  ring

end Split

omit [NeZero n] in
lemma du_marks {Y₁ Y₂ Z : LES n} {e : Z.toExtendedSurface.carrier ≃ₜ
    Y₁.toExtendedSurface.carrier ⊕ Y₂.toExtendedSurface.carrier}
    (he : Y₁.IsDisjointUnionVia Y₂ Z e) :
    (∀ x ∈ marks Y₁.toExtendedSurface, inlC e x ∈ marks Z.toExtendedSurface) ∧
    (∀ x ∈ marks Y₂.toExtendedSurface, inrC e x ∈ marks Z.toExtendedSurface) ∧
    ∀ x ∈ marks Z.toExtendedSurface,
      Sum.elim (· ∈ marks Y₁.toExtendedSurface) (· ∈ marks Y₂.toExtendedSurface) (e x) := by
  obtain ⟨⟨-, -, -, -, -, -, hZ, h₁, h₂⟩, -, -⟩ := he
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h₁ i
    exact ⟨j, by
      show Z.toExtendedSurface.param j (vtx 0) = e.symm (Sum.inl (bp _ i))
      rw [bp, ← hj, e.symm_apply_apply]⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := h₂ i
    exact ⟨j, by
      show Z.toExtendedSurface.param j (vtx 0) = e.symm (Sum.inr (bp _ i))
      rw [bp, ← hj, e.symm_apply_apply]⟩
  · rintro _ ⟨j, rfl⟩
    rcases hZ j with ⟨i, hi⟩ | ⟨i, hi⟩
    · show Sum.elim _ _ (e (Z.toExtendedSurface.param j (vtx 0)))
      rw [hi]
      exact ⟨i, rfl⟩
    · show Sum.elim _ _ (e (Z.toExtendedSurface.param j (vtx 0)))
      rw [hi]
      exact ⟨i, rfl⟩

end AverageMaps

namespace AverageMaps
theorem avgMap (h1 : SurfTop) (h2 : HomeoBdry) (h3 : BunFinite (ZMod n)) : AvgMap n := by
  intro Y₁ Y₂ h hp F hF
  have hm : h '' marks Y₁ = marks Y₂ := image_marks h hp (h2 Y₁ Y₂ h hp)
  show (Nat.card (Gam (ZMod n) (marks Y₂)) : ℂ)⁻¹ *
      ∑ᶠ x : Bun (ZMod n) Y₂.carrier (marks Y₂), F (pullEquiv h (Quotient.out x)) =
    (Nat.card (Gam (ZMod n) (marks Y₁)) : ℂ)⁻¹ *
      ∑ᶠ x : Bun (ZMod n) Y₁.carrier (marks Y₁), F (Quotient.out x)
  rw [Nat.card_congr (gamEquiv (A := ZMod n) h hm),
    finsum_congr_equiv (H' := gauge (ZMod n) (marks Y₂)) (pullEquiv h) (gauge_map h hm) F
      (ginv_gauge n hF)]
end AverageMaps

namespace AverageMaps
theorem avgDu (h1 : SurfTop) (h3 : BunFinite (ZMod n)) (h4 : SumSplit (ZMod n)) : AvgDu n := by
  intro Y₁ Y₂ Z e he F₁ F₂ hF₁ hF₂
  obtain ⟨m₁, m₂, m₃⟩ := du_marks n he
  have := (h3 Y₁.toExtendedSurface).1
  have := (h3 Y₂.toExtendedSurface).1
  exact avgP_split h4 e m₁ m₂ m₃ F₁ F₂ (ginv_gauge n hF₁) (ginv_gauge n hF₂)

end AverageMaps

end DijkgraafWitten
