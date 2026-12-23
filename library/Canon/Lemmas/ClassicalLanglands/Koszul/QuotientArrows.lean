import Canon.Lemmas.CategoryTheory.SameArrows
import Canon.Lemmas.ClassicalLanglands.Koszul.FreeObject
import Canon.Lemmas.ClassicalLanglands.Koszul.TotalCohomology
import Canon.Lemmas.ClassicalLanglands.Koszul.TotalQuotient

/-!
# Arrows from Koszul complexes and regular sequences of operators

Let some of the operators of a Koszul complex be regular in every order on the terms of a complex.
Then the arrows from the Koszul complex to this complex are those from the Koszul complex of the
other operators to the quotient by the images of the regular ones, in degrees lower by their number,
naturally in the complex.

## Main results

* `Koszul.haveSameArrows_freeObject`
-/

noncomputable section

universe w u v

open CategoryTheory CochainComplex DerivedCategory SatakeTheory.CoarseFunctor.Detect

namespace Koszul

variable {m n : ℕ} (σ : Fin m ↪o Fin n) {s : Finset (Fin n)} (hσ : ∀ i, i ∈ s ↔ i ∉ Set.range σ)

include hσ

section Cochains

variable {R : Type u} [Ring R] {M N : Type v} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {δ : Module.End R M} {f : Fin n → Module.End R M} {δ' : Module.End R N}
  {f' : Fin m → Module.End R N} (hc : ∀ i j, Commute (f i) (f j)) (hδ : δ ∘ₗ δ = 0)
  (hcδ : ∀ i, Commute δ (f i))
  (hs : ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ x, f i x ∈ imageSum f t → x ∈ imageSum f t)
  {g : M →ₗ[R] N} (hg : Function.Surjective g) (hker : LinearMap.ker g = imageSum f s)
  (hff' : ∀ j, f' j ∘ₗ g = g ∘ₗ f (σ j)) (hδδ' : δ' ∘ₗ g = g ∘ₗ δ)

include hc hδ hcδ hs hg hker hff' hδδ'

/-- Restriction of cochains to a subfamily of the operators, with values in a quotient. -/
theorem restrictCochain_map_quotient :
    (∀ a, total δ f a = 0 →
        total δ' f' (fun t => restrictCochain s g a (t.map σ.toEmbedding)) = 0) ∧
      (∀ b, total δ' f' b = 0 →
        ∃ a, total δ f a = 0 ∧ ∀ t, restrictCochain s g a (t.map σ.toEmbedding) = b t) ∧
      ∀ a, total δ f a = 0 → ((∃ c, total δ f c = a) ↔
        ∃ c, total δ' f' c = fun t => restrictCochain s g a (t.map σ.toEmbedding)) := by
  have h0 (t : Finset (Fin n)) : t ⊆ sᶜ ↔ ∃ u : Finset (Fin m), u.map σ.toEmbedding = t := by
    rw [show sᶜ = Finset.univ.map σ.toEmbedding by ext i; simp [hσ], Finset.subset_map_iff]
    exact ⟨fun ⟨u, _, hu⟩ => ⟨u, hu.symm⟩, fun ⟨u, hu⟩ => ⟨u, u.subset_univ, hu.symm⟩⟩
  let ρ (a : Finset (Fin m) → N) (t : Finset (Fin n)) : N := a (Finset.univ.filter (σ · ∈ t))
  have hρ (a : Finset (Fin m) → N) (t : Finset (Fin m)) : ρ a (t.map σ.toEmbedding) = a t :=
    congrArg a (by ext; simp)
  let F : Fin n → Module.End R N := Function.extend σ f' 0
  have hF : F ∘ σ = f' := Function.extend_comp σ.injective _ _
  have ht (a : Finset (Fin n) → N) (u : Finset (Fin m)) : total δ' F a (u.map σ.toEmbedding) =
      total δ' f' (fun u => a (u.map σ.toEmbedding)) u := by
    rw [total_map, hF]
  obtain ⟨h1, h2, h3⟩ := restrictCochain_quotient (f' := F) hc hδ hcδ hs hg hker (fun j hj => by
    obtain ⟨i, rfl⟩ := not_not.1 fun h => hj ((hσ j).2 h)
    exact (congrArg (· ∘ₗ _) (congrFun hF i)).trans (hff' i)) hδδ'
  refine ⟨fun a ha => funext fun u => (ht _ u).symm.trans (h1 a ha _ ((h0 _).2 ⟨u, rfl⟩)),
    fun b hb => ?_, fun a ha => (h3 a ha).trans ⟨fun ⟨c, hc⟩ => ⟨fun u => c (u.map σ.toEmbedding),
      funext fun u => (ht c u).symm.trans (hc _ ((h0 _).2 ⟨u, rfl⟩))⟩, fun ⟨c, hc⟩ =>
        ⟨ρ c, fun t htσ => ?_⟩⟩⟩
  · obtain ⟨a, ha, hab⟩ := h2 (ρ b) fun t htσ => by
      obtain ⟨u, rfl⟩ := (h0 t).1 htσ
      exact (ht _ u).trans (congrFun ((congrArg (total δ' f') (funext (hρ b))).trans hb) u)
    exact ⟨a, ha, fun u => (hab _ ((h0 _).2 ⟨u, rfl⟩)).trans (hρ b u)⟩
  · obtain ⟨u, rfl⟩ := (h0 t).1 htσ
    exact (ht _ u).trans (congrFun ((congrArg (total δ' f') (funext (hρ c))).trans hc) u)

/-- Values of total cocycles of one degree correspond to those for the quotient. -/
theorem exists_equiv_restrictCochain {π : ℤ → Module.End R M} {π' : ℤ → Module.End R N}
    (hπ : IsGrading δ f π) (hππ' : ∀ j, π' j ∘ₗ g = g ∘ₗ π j) {d d' : ℤ} (hd : d + m = d' + n)
    {X X' : Type*} [AddGroup X] [AddGroup X'] {θ : LinearMap.ker (total δ f) →+ X}
    (hθ : Function.Surjective θ) (hθ0 : ∀ a, θ a = 0 ↔ ∃ c, total δ f c = totalPart π d a)
    {θ' : LinearMap.ker (total δ' f') →+ X'} (hθ' : Function.Surjective θ')
    (hθ0' : ∀ a, θ' a = 0 ↔ ∃ c, total δ' f' c = totalPart π' d' a) :
    ∃ e : X ≃ X', ∀ a, ∃ a', (∀ t, a'.1 t = restrictCochain s g a.1 (t.map σ.toEmbedding)) ∧
      e (θ a) = θ' a' := by
  obtain ⟨h1, h2, h3⟩ := restrictCochain_map_quotient σ hσ hc hδ hcδ hs hg hker hff' hδδ'
  let κ : LinearMap.ker (total δ f) →+ LinearMap.ker (total δ' f') :=
    AddMonoidHom.mk' (fun a => ⟨_, h1 a.1 a.2⟩) fun a b => Subtype.ext
      (funext fun t => (congrArg (_ • ·) (map_add g _ _)).trans (zsmul_add _ _ _))
  have hκ : Function.Surjective (θ'.comp κ) := hθ'.comp fun b => by
    obtain ⟨a, ha, hab⟩ := h2 b.1 b.2
    exact ⟨⟨a, ha⟩, Subtype.ext (funext hab)⟩
  have hcard (t : Finset (Fin m)) : d - (t.map σ.toEmbedding ∪ s).card = d' - t.card := by
    have h4 : sᶜ.card = m := by
      rw [show sᶜ = Finset.univ.map σ.toEmbedding by ext i; simp [hσ], Finset.card_map,
        Finset.card_univ, Fintype.card_fin]
    have h5 : Disjoint (t.map σ.toEmbedding) s := Finset.disjoint_left.2 fun i hi hi' => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
      exact (hσ _).1 hi' ⟨j, rfl⟩
    have h6 := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at h6
    rw [Finset.card_union_of_disjoint h5, Finset.card_map]
    omega
  have hk : θ.ker = (θ'.comp κ).ker := AddSubgroup.ext fun a => by
    refine (hθ0 a).trans (((h3 _ ?_).trans ?_).trans (hθ0' (κ a)).symm)
    · rw [hπ.total_totalPart, a.2, map_zero]
    · refine exists_congr fun c => Eq.congr_right (funext fun t => ?_)
      rw [restrictCochain, totalPart_apply, hcard]
      exact (congrArg (_ • ·) (LinearMap.congr_fun (hππ' _) _).symm).trans
        (map_zsmul (π' (d' - t.card)) _ (g _)).symm
  let e₁ := QuotientAddGroup.quotientKerEquivOfSurjective θ hθ
  let e₂ := QuotientAddGroup.quotientKerEquivOfSurjective (θ'.comp κ) hκ
  exact ⟨(e₁.symm.trans ((QuotientAddGroup.quotientAddEquivOfEq hk).trans e₂)).toEquiv,
    fun a => ⟨κ a, fun _ => rfl, congrArg (fun x => e₂ (QuotientAddGroup.quotientAddEquivOfEq hk x))
      (e₁.symm_apply_eq.2 rfl : e₁.symm (θ a) = QuotientAddGroup.mk a)⟩⟩

end Cochains

section Sums

variable {D : Type u} [Ring D] {K K' : CochainComplex (ModuleCat.{u} D) ℤ}

omit hσ

/-- Maps of complexes induce maps of their direct sums. -/
theorem exists_sumObj_map (u : K ⟶ K') : ∃ U : sumObj K ⟶ sumObj K',
    (∀ i, U ≫ sumπ K' i = sumπ K i ≫ u.f i) ∧ sumDiff K ≫ U = U ≫ sumDiff K' := by
  let U : sumObj K ⟶ sumObj K' :=
    ModuleCat.ofHom (DirectSum.toModule D ℤ _ fun i => (u.f i ≫ sumι K' i).hom)
  have hU (i : ℤ) : sumι K i ≫ U = u.f i ≫ sumι K' i :=
    ModuleCat.hom_ext (LinearMap.ext fun x => DirectSum.toModule_lof D (N := sumObj K')
      (φ := fun i => (u.f i ≫ sumι K' i).hom) i x)
  refine ⟨U, fun i => sumObj_hom_ext K fun j => ?_, sumObj_hom_ext K fun j => ?_⟩
  · rw [← Category.assoc, hU, Category.assoc]
    by_cases h : j = i
    · subst h
      rw [sumι_sumπ, sumι_sumπ_assoc, Category.comp_id]
    · rw [sumι_sumπ_of_ne K' h, sumι_sumπ_of_ne_assoc K h, Limits.comp_zero, Limits.zero_comp]
  · rw [← Category.assoc, ← Category.assoc, hU, sumι_sumDiff K rfl, Category.assoc,
      sumι_sumDiff K' rfl, Linear.units_smul_comp, Linear.comp_units_smul, Category.assoc, hU,
      u.comm_assoc]

/-- Elements of the direct sum of a complex are in a sum of images if their components are so. -/
theorem mem_imageSum_sumOp_iff {v : Fin n → D} {t : Finset (Fin n)} {x : sumObj K} :
    x ∈ imageSum (sumOp K v) t ↔
      ∀ i, sumπ K i x ∈ imageSum (fun j => Module.toModuleEnd ℤ (K.X i) (v j)) t := by
  classical
  refine ⟨fun h i => ?_, fun h => ?_⟩
  · obtain ⟨b, rfl⟩ := mem_imageSum_iff.1 h
    refine mem_imageSum_iff.2 ⟨fun j => sumπ K i (b j), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_smul (sumπ K i).hom (v j) (b j)).symm
  · rw [← DirectSum.sum_support_of x]
    refine sum_mem fun i _ => ?_
    obtain ⟨b, hb⟩ := mem_imageSum_iff.1 (h i)
    refine mem_imageSum_iff.2 ⟨fun j => sumι K i (b j), ?_⟩
    refine (Finset.sum_congr rfl fun j _ => (map_smul (sumι K i).hom (v j) (b j)).symm).trans ?_
    exact (map_sum (sumι K i).hom _ _).symm.trans (congrArg (sumι K i) hb)

end Sums

variable {D D' : Type u} [Ring D] [Ring D'] {v : Fin n → D} (hv : ∀ i j, Commute (v i) (v j))
  {v' : Fin m → D'} (hv' : ∀ i j, Commute (v' i) (v' j)) [HasDerivedCategory.{w} (ModuleCat.{u} D)]
  [HasDerivedCategory.{w} (ModuleCat.{u} D')] {B : Type*} [Category* B]
  {S : B ⥤ CochainComplex (ModuleCat.{u} D) ℤ} {S' : B ⥤ CochainComplex (ModuleCat.{u} D') ℤ}

/-- **Arrows from Koszul complexes to complexes and their quotients** by the images of regular
operators, naturally in the complexes. -/
theorem haveSameArrows_freeObject
    (hs : ∀ K l, ∀ i ∈ s, ∀ t ⊆ s, i ∉ t → ∀ x : (S.obj K).X l,
      v i • x ∈ imageSum (fun j => Module.toModuleEnd ℤ ((S.obj K).X l) (v j)) t →
        x ∈ imageSum (fun j => Module.toModuleEnd ℤ ((S.obj K).X l) (v j)) t)
    (g : ∀ K l, (S.obj K).X l →+ (S'.obj K).X l) (hg : ∀ K l, Function.Surjective (g K l))
    (hker : ∀ K l x, g K l x = 0 ↔
      x ∈ imageSum (fun j => Module.toModuleEnd ℤ ((S.obj K).X l) (v j)) s)
    (hgv : ∀ K l j x, v' j • g K l x = g K l (v (σ j) • x))
    (hgd : ∀ K i j x, (S'.obj K).d i j (g K i x) = g K j ((S.obj K).d i j x))
    (hgu : ∀ ⦃K K' : B⦄ (u : K ⟶ K') l x, (S'.map u).f l (g K l x) = g K' l ((S.map u).f l x))
    {d d' : ℤ} (hd : d + m = d' + n) :
    HaveSameArrows (S ⋙ Q ⋙ shiftFunctor _ d) (freeObject v hv) (S' ⋙ Q ⋙ shiftFunctor _ d')
      (freeObject v' hv') := by
  obtain ⟨θ, hθ, hθ0, hθn⟩ := exists_totalArrow v hv d
  obtain ⟨θ', hθ', hθ0', hθn'⟩ := exists_totalArrow v' hv' d'
  let G (K) : sumObj (S.obj K) →ₗ[ℤ] sumObj (S'.obj K) := (DirectSum.map (g K)).toIntLinearMap
  have hG (K i) (x : sumObj (S.obj K)) : sumπ _ i (G K x) = g K i (sumπ _ i x) :=
    DirectSum.map_apply (g K) i x
  have hext (K) {x y : sumObj (S'.obj K)} (h : ∀ i, sumπ _ i x = sumπ _ i y) : x = y :=
    DFinsupp.ext h
  have hdiff {D : Type u} [Ring D] (L : CochainComplex (ModuleCat.{u} D) ℤ) (i : ℤ)
      (x : sumObj L) : sumπ L i (sumDelta L x) =
        (i.negOnePow : ℤ) • L.d (i - 1) i (sumπ L (i - 1) x) :=
    congr($(sumDiff_sumπ L (sub_add_cancel i 1)) x)
  have hproj {D : Type u} [Ring D] (L : CochainComplex (ModuleCat.{u} D) ℤ) (i j : ℤ)
      (x : sumObj L) : sumπ L i (sumProj L j x) = if j = i then sumπ L i x else 0 := by
    split_ifs with h
    · subst h
      exact congr($(sumι_sumπ L j) (sumπ L j x))
    · exact congr($(sumι_sumπ_of_ne L h) (sumπ L j x))
  choose e he using fun K => exists_equiv_restrictCochain σ hσ (g := G K)
    (fun i j => (hv i j).map (Module.toModuleEnd ℤ (sumObj (S.obj K))))
    (sumDelta_comp_sumDelta _) (commute_sumDelta_sumOp _ v)
    (fun i hi t ht hit x hx => mem_imageSum_sumOp_iff.2 fun l => hs K l i hi t ht hit _
      (map_smul (sumπ (S.obj K) l).hom (v i) x ▸ mem_imageSum_sumOp_iff.1 hx l))
    ((DirectSum.map_surjective (f := g K)).2 (hg K)) (Submodule.ext fun x => by
      refine Iff.trans ?_ mem_imageSum_sumOp_iff.symm
      exact ⟨fun h i => (hker K i _).1 ((hG K i x).symm.trans ((congrArg _ h).trans (map_zero _))),
        fun h => hext K fun i => (hG K i x).trans (((hker K i _).2 (h i)).trans (map_zero _).symm)⟩)
    (fun j => LinearMap.ext fun x => hext K fun i => by
      refine (map_smul (sumπ (S'.obj K) i).hom (v' j) (G K x)).trans ?_
      refine (congrArg (v' j • ·) (hG K i x)).trans ((hgv K i j _).trans ?_)
      exact (congrArg (g K i) (map_smul (sumπ (S.obj K) i).hom (v (σ j)) x).symm).trans
        (hG K i _).symm)
    (LinearMap.ext fun x => hext K fun i => by
      refine (hdiff _ _ _).trans (Eq.trans ?_ (hG K i _).symm)
      rw [hdiff, map_zsmul, hG, hgd]) (isGrading_sumProj _ v)
    (fun j => LinearMap.ext fun x => hext K fun i => by
      refine (hproj _ _ _ _).trans (Eq.trans ?_ (hG K i _).symm)
      rw [hproj, hG, apply_ite (g K i), map_zero]) hd (hθ (S.obj K)) (hθ0 _) (hθ' (S'.obj K))
        (hθ0' _)
  refine ⟨e, fun K K' u φ => ?_⟩
  obtain ⟨b, rfl⟩ := hθ _ φ
  obtain ⟨U, hU, hUd⟩ := exists_sumObj_map (S.map u)
  let b₁ : LinearMap.ker (total (sumDelta (S.obj K')) (sumOp (S.obj K') v)) :=
    ⟨fun t => U (b.1 t), funext fun t => by
      refine (map_total (δ := sumDelta (S.obj K)) (f := sumOp (S.obj K) v)
        (δ' := sumDelta (S.obj K')) (f' := sumOp (S.obj K') v)
        (g := U.hom.toAddMonoidHom.toIntLinearMap)
        (fun j _ => LinearMap.ext fun x => (map_smul U.hom (v j) x).symm)
        (LinearMap.ext fun x => congr($hUd.symm x)) b.1).symm.trans ?_
      exact (congrArg U.hom (congrFun b.2 t)).trans (map_zero U.hom)⟩
  obtain ⟨b', hb, hb'⟩ := he K b
  obtain ⟨b₁', hb₁, hb₁'⟩ := he K' b₁
  have h1 := hθn (S.map u) b b₁ fun t i => congr($(hU i) (b.1 t))
  have h2 := hθn' (S'.map u) b' b₁' fun t i => by
    rw [hb, hb₁, restrictCochain, restrictCochain, map_zsmul, map_zsmul, map_zsmul, hG, hG, hgu]
    exact congrArg (fun x => _ • g K' i x) congr($(hU i) _)
  exact (congrArg (e K') h1.symm).trans (hb₁'.trans (h2.trans (congrArg (· ≫ _) hb'.symm)))

end Koszul
