/-
Minimal fibrations of simplicial sets.
-/
import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyLifting

/-!
# Minimal fibrations of simplicial sets

* `SSet.HomotopicRel`: homotopy over the base relative to a subcomplex, an equivalence relation
  for fibrations.
* `SSet.IsMinimalKanFibration`: minimal fibrations; they are stable under base change.
* `SSet.exists_minimal_retract`: every fibration has a minimal subfibration which is a deformation
  retract over the base.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial HomotopicalAlgebra Limits
  Opposite
open SSet.modelCategoryQuillen

namespace SSet

variable {X E B : SSet.{u}} {p : E ⟶ B}

/-- Two maps are homotopic over the base relative to a subcomplex. -/
def HomotopicRel (p : E ⟶ B) (A : X.Subcomplex) (a b : X ⟶ E) : Prop :=
  ∃ H : X ⊗ Δ[1] ⟶ E, ι₀ ≫ H = a ∧ ι₁ ≫ H = b ∧
    A.ι ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι ≫ a ∧ H ≫ p = fst _ _ ≫ a ≫ p

namespace HomotopicRel

variable {A : X.Subcomplex} {a b c : X ⟶ E}

theorem refl (p : E ⟶ B) (A : X.Subcomplex) (a : X ⟶ E) : HomotopicRel p A a a :=
  ⟨fst _ _ ≫ a, by simp, by simp, by rw [whiskerRight_fst_assoc], by rw [Category.assoc]⟩

theorem comp_right (h : HomotopicRel p A a b) : a ≫ p = b ≫ p := by
  obtain ⟨H, h₀, h₁, hA, hB⟩ := h
  rw [← h₁, Category.assoc, hB, ι₁_fst_assoc]

theorem ι_comp (h : HomotopicRel p A a b) : A.ι ≫ a = A.ι ≫ b := by
  obtain ⟨H, h₀, h₁, hA, hB⟩ := h
  rw [← h₁, ← ι₁_comp_assoc A.ι H, hA, ι₁_fst_assoc]

theorem trans' [Fibration p] (h : HomotopicRel p A a b) (h' : HomotopicRel p A a c) :
    HomotopicRel p A b c := by
  obtain ⟨H, h₀, h₁, hA, hB⟩ := h
  obtain ⟨H', h₀', h₁', hA', hB'⟩ := h'
  obtain ⟨K, k₀, k₁, kA, kB⟩ := exists_homotopy_ends₁ A H H' (h₀.trans h₀'.symm)
    (hA.trans hA'.symm) (hB.trans hB'.symm)
  exact ⟨K, k₀.trans h₁, k₁.trans h₁', by rw [kA, h₁], by rw [kB, reassoc_of% h₁]⟩

theorem symm [Fibration p] (h : HomotopicRel p A a b) : HomotopicRel p A b a :=
  h.trans' (refl p A a)

theorem trans [Fibration p] (h : HomotopicRel p A a b) (h' : HomotopicRel p A b c) :
    HomotopicRel p A a c :=
  h.symm.trans' h'

end HomotopicRel

/-- A fibration is minimal when simplices that are homotopic over the base relative to their
boundaries are equal. -/
structure IsMinimalKanFibration (p : E ⟶ B) : Prop where
  fibration : Fibration p
  eq_of_homotopicRel : ∀ {n : ℕ} {a b : Δ[n] ⟶ E}, HomotopicRel p ∂Δ[n] a b → a = b

/-- Minimal fibrations are stable under base change. -/
theorem IsMinimalKanFibration.of_isPullback {E' B' : SSet.{u}} {f : E' ⟶ E} {p' : E' ⟶ B'}
    {g : B' ⟶ B} (h : IsPullback f p' p g) (hp : IsMinimalKanFibration p) :
    IsMinimalKanFibration p' where
  fibration := by
    rw [modelCategoryQuillen.fibration_iff]
    exact MorphismProperty.of_isPullback h ((modelCategoryQuillen.fibration_iff p).1 hp.fibration)
  eq_of_homotopicRel {n a b} hab := by
    refine h.hom_ext (hp.eq_of_homotopicRel ?_) hab.comp_right
    obtain ⟨H, h₀, h₁, hA, hB⟩ := hab
    refine ⟨H ≫ f, ?_, ?_, ?_, ?_⟩
    · rw [reassoc_of% h₀]
    · rw [reassoc_of% h₁]
    · rw [reassoc_of% hA]
    · simp only [Category.assoc, h.w, reassoc_of% hB]

section Degenerate

theorem σ_eq_σ_of_δ_eq {k : ℕ} {i j : Fin (k + 1)} (u v : E _⦋k⦌)
    (h : ∀ l, E.δ l (E.σ i u) = E.δ l (E.σ j v)) : E.σ i u = E.σ j v := by
  wlog hij : i ≤ j generalizing i j u v
  · exact (this v u (fun l => (h l).symm) (le_of_not_ge hij)).symm
  obtain rfl | hij := eq_or_lt_of_le hij
  · congr 1
    have := h i.castSucc
    rwa [δ_comp_σ_self_apply, δ_comp_σ_self_apply] at this
  obtain _ | k := k
  · omega
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
  have hij' : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hij
  obtain ⟨i, rfl⟩ : ∃ i' : Fin (k + 1), i'.castSucc = i :=
    Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hij)
  have hij'' : i ≤ j := Fin.castSucc_le_castSucc_iff.1 hij'
  have hu : u = E.σ j (E.δ i.castSucc v) := by
    have := h i.castSucc.castSucc
    rwa [δ_comp_σ_self_apply, δ_comp_σ_of_le_apply (i := i.castSucc) (j := j) hij'] at this
  have hx : E.σ i.castSucc u = E.σ j.succ (E.σ i (E.δ i.castSucc v)) := by
    rw [hu, σ_comp_σ_apply hij'']
  have hv := h j.succ.castSucc
  rw [hx, δ_comp_σ_self_apply, δ_comp_σ_self_apply] at hv
  rw [hx, hv]

theorem eq_of_mem_degenerate {n : ℕ} {a b : Δ[n] ⟶ E}
    (ha : yonedaEquiv a ∈ E.degenerate n) (hb : yonedaEquiv b ∈ E.degenerate n)
    (h : ∂Δ[n].ι ≫ a = ∂Δ[n].ι ≫ b) : a = b := by
  obtain _ | k := n
  · simp at ha
  have hf : ∀ l, stdSimplex.δ l ≫ a = stdSimplex.δ l ≫ b := fun l => by
    rw [← boundary.ι_ι, Category.assoc, h, Category.assoc]
  rw [degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at ha hb
  obtain ⟨i, u, hu⟩ := ha
  obtain ⟨j, v, hv⟩ := hb
  apply yonedaEquiv.injective
  rw [← hu, ← hv]
  refine σ_eq_σ_of_δ_eq u v fun l => ?_
  rw [hu, hv, ← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, hf l]

end Degenerate

section Representative

variable (p) {n : ℕ}

/-- A representative of the class of a simplex, degenerate when the class has a degenerate
member. -/
def minimalRep (a : Δ[n] ⟶ E) : Δ[n] ⟶ E :=
  haveI : Nonempty (Δ[n] ⟶ E) := ⟨a⟩
  Classical.epsilon fun c => HomotopicRel p ∂Δ[n] a c ∧
    (yonedaEquiv c ∈ E.degenerate n ∨
      ∀ d, HomotopicRel p ∂Δ[n] a d → yonedaEquiv d ∉ E.degenerate n)

theorem minimalRep_spec (a : Δ[n] ⟶ E) :
    HomotopicRel p ∂Δ[n] a (minimalRep p a) ∧
      (yonedaEquiv (minimalRep p a) ∈ E.degenerate n ∨
        ∀ d, HomotopicRel p ∂Δ[n] a d → yonedaEquiv d ∉ E.degenerate n) := by
  refine Classical.epsilon_spec (p := fun c => HomotopicRel p ∂Δ[n] a c ∧
    (yonedaEquiv c ∈ E.degenerate n ∨
      ∀ d, HomotopicRel p ∂Δ[n] a d → yonedaEquiv d ∉ E.degenerate n)) ?_
  by_cases h : ∃ d, HomotopicRel p ∂Δ[n] a d ∧ yonedaEquiv d ∈ E.degenerate n
  · obtain ⟨d, hd⟩ := h
    exact ⟨d, hd.1, Or.inl hd.2⟩
  · exact ⟨a, .refl p _ a, Or.inr fun d hd hd' => h ⟨d, hd, hd'⟩⟩

variable [Fibration p]

theorem minimalRep_eq {a b : Δ[n] ⟶ E} (h : HomotopicRel p ∂Δ[n] a b) :
    minimalRep p a = minimalRep p b := by
  have : ∀ c, HomotopicRel p ∂Δ[n] a c ↔ HomotopicRel p ∂Δ[n] b c :=
    fun c => ⟨fun hc => h.trans' hc, fun hc => h.trans hc⟩
  simp only [minimalRep, this]

theorem minimalRep_minimalRep (a : Δ[n] ⟶ E) :
    minimalRep p (minimalRep p a) = minimalRep p a :=
  (minimalRep_eq p (minimalRep_spec p a).1).symm

omit [Fibration p] in
theorem minimalRep_of_degenerate {a : Δ[n] ⟶ E} (ha : yonedaEquiv a ∈ E.degenerate n) :
    minimalRep p a = a := by
  obtain ⟨h₁, h₂⟩ := minimalRep_spec p a
  exact eq_of_mem_degenerate (h₂.resolve_right fun h => h a (.refl p _ a) ha) ha h₁.ι_comp.symm

/-- The subcomplex of simplices all of whose faces and degeneracies are representatives. -/
def minimalSubcomplex : E.Subcomplex where
  obj m := {x | ∀ (k : ℕ) (f : ⦋k⦌ ⟶ m.unop),
    minimalRep p (yonedaEquiv.symm (E.map f.op x)) = yonedaEquiv.symm (E.map f.op x)}
  map {m m'} g x hx k f := by
    rw [← Functor.map_comp_apply]
    exact hx k (f ≫ g.unop)

omit [Fibration p] in
theorem minimalRep_of_range_le {a : Δ[n] ⟶ E}
    (h : Subcomplex.range a ≤ minimalSubcomplex p) : minimalRep p a = a := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff] at h
  simpa using h n (𝟙 _)

omit [Fibration p] in
theorem range_le_minimalSubcomplex {a : Δ[n] ⟶ E} (ha : minimalRep p a = a)
    (h : Subcomplex.range (∂Δ[n].ι ≫ a) ≤ minimalSubcomplex p) :
    Subcomplex.range a ≤ minimalSubcomplex p := by
  rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
  intro k f
  rw [← yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
  by_cases hf : Function.Surjective f.toOrderHom
  · have : Epi f := SimplexCategory.epi_iff_surjective.2 hf
    by_cases hk : k = n
    · subst hk
      obtain rfl : f = 𝟙 _ := by
        have : IsIso f := (SimplexCategory.isIso_iff_of_epi f).2 rfl
        exact SimplexCategory.eq_id_of_isIso f
      rw [show stdSimplex.map (𝟙 ⦋k⦌) = 𝟙 (Δ[k] : SSet.{u}) from stdSimplex.map_id _]
      simpa using ha
    · refine minimalRep_of_degenerate p ?_
      have hn : n < k := lt_of_le_of_ne (SimplexCategory.len_le_of_epi f) (Ne.symm hk)
      rw [mem_degenerate_iff]
      refine ⟨n, hn, f, inferInstance, yonedaEquiv a, yonedaEquiv.symm.injective ?_⟩
      rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
  · have hmem : stdSimplex.objEquiv.symm f ∈ ∂Δ[n].obj (op ⦋k⦌) := hf
    have h' := h _ ⟨⟨_, hmem⟩, rfl⟩
    have h'' := h' k (𝟙 _)
    simp only [op_id, CategoryTheory.Functor.map_id, types_id_apply] at h''
    convert h'' using 2 <;>
    · apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, yonedaEquiv_comp, yonedaEquiv_map]
      rfl

end Representative

section Paths

/-- The tautological simplex. -/
def idSimplex (m : SimplexCategoryᵒᵖ) : (stdSimplex.{u}.obj m.unop).obj m :=
  stdSimplex.objEquiv.symm (𝟙 m.unop)

theorem map_idSimplex {m k : SimplexCategoryᵒᵖ} (f : m ⟶ k) :
    (stdSimplex.{u}.map f.unop).app k (idSimplex k) = (stdSimplex.obj m.unop).map f (idSimplex m) :=
  stdSimplex.objEquiv.injective ((Category.id_comp f.unop).trans (Category.comp_id _).symm)

variable (p) (M : E.Subcomplex)

/-- The simplicial set of homotopies over the base whose end lies in a subcomplex. -/
def pathsInto : SSet.{u} where
  obj m := {H : stdSimplex.obj m.unop ⊗ Δ[1] ⟶ E //
    H ≫ p = fst _ _ ≫ ι₀ ≫ H ≫ p ∧ Subcomplex.range (ι₁ ≫ H) ≤ M}
  map f := TypeCat.ofHom fun H => ⟨stdSimplex.map f.unop ▷ Δ[1] ≫ H.1,
    by rw [Category.assoc, H.2.1]; simp,
    by
      rw [← Category.assoc, ι₁_comp, Category.assoc]
      exact le_trans (by rw [Subcomplex.range_comp]; exact Subcomplex.image_le_range _ _) H.2.2⟩
  map_id m := ConcreteCategory.hom_ext _ _ fun H => Subtype.ext (by
    change stdSimplex.map (𝟙 m.unop) ▷ Δ[1] ≫ H.1 = H.1
    rw [stdSimplex.{u}.map_id, id_whiskerRight, Category.id_comp])
  map_comp f g := ConcreteCategory.hom_ext _ _ fun H => Subtype.ext (by
    change stdSimplex.map (g.unop ≫ f.unop) ▷ Δ[1] ≫ H.1 =
      stdSimplex.map g.unop ▷ Δ[1] ≫ stdSimplex.map f.unop ▷ Δ[1] ≫ H.1
    rw [stdSimplex.{u}.map_comp, comp_whiskerRight, Category.assoc])

variable {p M} {Z Z' : SSet.{u}}

/-- The homotopy given by a map into the paths. -/
def pathsIntoUncurry (ψ : Z ⟶ pathsInto p M) : Z ⊗ Δ[1] ⟶ E where
  app m := TypeCat.ofHom fun zt => (ψ.app m zt.1).1.app m (idSimplex m, zt.2)
  naturality m k f := ConcreteCategory.hom_ext _ _ fun zt => by
    have h₁ := NatTrans.naturality_apply ψ f zt.1
    change (ψ.app k (Z.map f zt.1)).1.app k (idSimplex k, Δ[1].map f zt.2) =
      E.map f ((ψ.app m zt.1).1.app m (idSimplex m, zt.2))
    rw [h₁]
    let q : (stdSimplex.{u}.obj m.unop ⊗ Δ[1]).obj m := ⟨idSimplex m, zt.2⟩
    refine Eq.trans ?_ (NatTrans.naturality_apply (ψ.app m zt.1).1 f q)
    change (ψ.app m zt.1).1.app k ((stdSimplex.map f.unop).app k (idSimplex k), Δ[1].map f zt.2) =
      (ψ.app m zt.1).1.app k ((stdSimplex.obj m.unop).map f (idSimplex m), Δ[1].map f zt.2)
    rw [map_idSimplex]

theorem pathsIntoUncurry_comp (φ : Z' ⟶ Z) (ψ : Z ⟶ pathsInto p M) :
    pathsIntoUncurry (φ ≫ ψ) = φ ▷ Δ[1] ≫ pathsIntoUncurry ψ :=
  rfl

theorem val_app_eq (ψ : Z ⟶ pathsInto p M) {n : ℕ} (z : Z _⦋n⦌) :
    (ψ.app _ z).1 = yonedaEquiv.symm z ▷ Δ[1] ≫ pathsIntoUncurry ψ := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun ft => ?_)
  obtain ⟨f, t⟩ := ft
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective f
  have h₁ := NatTrans.naturality_apply ψ g.op z
  change _ = (ψ.app m ((yonedaEquiv.symm z).app m (stdSimplex.objEquiv.symm g))).1.app m
    (idSimplex m, t)
  rw [show (yonedaEquiv.symm z).app m (stdSimplex.objEquiv.symm g) = Z.map g.op z from rfl, h₁]
  change _ = (ψ.app _ z).1.app m
    ((stdSimplex.map g).app m (idSimplex m), t)
  congr 2
  exact stdSimplex.objEquiv.injective (Category.id_comp g).symm

theorem pathsIntoUncurry_injective :
    Function.Injective (pathsIntoUncurry (p := p) (M := M) (Z := Z)) := by
  intro ψ ψ' h
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext ?_)
  obtain ⟨⟨n⟩⟩ := m
  rw [val_app_eq ψ z, val_app_eq ψ' z, h]

theorem pathsIntoUncurry_comp_proj (ψ : Z ⟶ pathsInto p M) :
    pathsIntoUncurry ψ ≫ p = fst _ _ ≫ ι₀ ≫ pathsIntoUncurry ψ ≫ p := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun zt => ?_)
  let q : (stdSimplex.{u}.obj m.unop ⊗ Δ[1]).obj m := ⟨idSimplex m, zt.2⟩
  exact ConcreteCategory.congr_hom (congr_app (ψ.app m zt.1).2.1 m) q

theorem range_ι₁_pathsIntoUncurry (ψ : Z ⟶ pathsInto p M) :
    Subcomplex.range (ι₁ ≫ pathsIntoUncurry ψ) ≤ M := by
  rintro m _ ⟨z, rfl⟩
  exact (ψ.app m z).2.2 m ⟨idSimplex m, rfl⟩

/-- The starting point of a path. -/
def pathsIntoStart : pathsInto p M ⟶ E where
  app m := TypeCat.ofHom fun H => (ι₀ ≫ H.1).app m (idSimplex m)
  naturality m k f := ConcreteCategory.hom_ext _ _ fun H => by
    refine Eq.trans ?_ (NatTrans.naturality_apply (ι₀ ≫ H.1) f (idSimplex m))
    change (ι₀ ≫ stdSimplex.map f.unop ▷ Δ[1] ≫ H.1).app k (idSimplex k) = _
    rw [ι₀_comp_assoc]
    change (ι₀ ≫ H.1).app k ((stdSimplex.map f.unop).app k (idSimplex k)) = _
    rw [map_idSimplex]

theorem comp_pathsIntoStart (ψ : Z ⟶ pathsInto p M) :
    ψ ≫ pathsIntoStart = ι₀ ≫ pathsIntoUncurry ψ :=
  rfl

/-- The constant paths on the subcomplex. -/
def pathsIntoConst : (M : SSet) ⟶ pathsInto p M where
  app m := TypeCat.ofHom fun x =>
    ⟨fst _ _ ≫ (yonedaEquiv (n := m.unop)).symm x ≫ M.ι,
      by simp only [Category.assoc]; exact congrArg (fst _ _ ≫ ·) (ι₀_fst_assoc _ _).symm, by
      rw [ι₁_fst_assoc]
      exact le_trans (by rw [Subcomplex.range_comp]; exact Subcomplex.image_le_range _ _)
        (Subfunctor.range_ι M).le⟩
  naturality m k f := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
    change fst _ _ ≫ (yonedaEquiv (n := k.unop)).symm ((M : SSet).map f x) ≫ M.ι =
      stdSimplex.map f.unop ▷ Δ[1] ≫ fst _ _ ≫ (yonedaEquiv (n := m.unop)).symm x ≫ M.ι
    rw [whiskerRight_fst_assoc, ← Category.assoc (stdSimplex.map f.unop)]
    congr 2
    exact (yonedaEquiv_symm_naturality_left f.unop x).symm)

theorem pathsIntoUncurry_const :
    pathsIntoUncurry (pathsIntoConst (p := p) (M := M)) = fst _ _ ≫ M.ι := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun xt => ?_)
  obtain ⟨x, t⟩ := xt
  change M.ι.app m (((yonedaEquiv (n := m.unop)).symm x).app m (idSimplex m)) = M.ι.app m x
  congr 1
  exact ConcreteCategory.congr_hom ((M : SSet).map_id m) x

end Paths

section Retract

variable (p) [Fibration p]

theorem rlp_pathsIntoStart :
    modelCategoryQuillen.I.rlp (pathsIntoStart (p := p) (M := minimalSubcomplex p)) := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {ψ a} sq => ?_⟩
  have hψ : ι₀ ≫ pathsIntoUncurry ψ = ∂Δ[n].ι ≫ a := (comp_pathsIntoStart ψ).symm.trans sq.w
  obtain ⟨H, h₀, hA, hB⟩ := exists_lift_homotopy₀ ∂Δ[n] (p := p) a (pathsIntoUncurry ψ)
    (fst _ _ ≫ a ≫ p) hψ (by rw [ι₀_fst_assoc])
    (by rw [pathsIntoUncurry_comp_proj, reassoc_of% hψ, whiskerRight_fst_assoc])
  obtain ⟨⟨K, k₀, k₁, kA, kB⟩, -⟩ := minimalRep_spec p (ι₁ ≫ H)
  obtain ⟨L, l₀, l₁, lA, lB⟩ := exists_homotopy_trans ∂Δ[n] H K k₀.symm kA
    (by rw [kB, Category.assoc])
  rw [k₁] at l₁
  rw [h₀] at l₀
  rw [hA] at lA
  rw [hB] at lB
  let el : (pathsInto p (minimalSubcomplex p)) _⦋n⦌ := ⟨L, by
    change L ≫ p = fst Δ[n] Δ[1] ≫ ι₀ ≫ L ≫ p
    rw [lB, ι₀_fst_assoc], by
    refine range_le_minimalSubcomplex p ?_ ?_
    · rw [l₁]
      exact minimalRep_minimalRep p _
    · rw [← ι₁_comp_assoc, lA]
      exact range_ι₁_pathsIntoUncurry ψ⟩
  have hl : pathsIntoUncurry (yonedaEquiv.symm el) = L := by
    have := val_app_eq (yonedaEquiv.symm el) (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    rw [show yonedaEquiv.symm (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = 𝟙 (Δ[n] : SSet.{u}) from
      yonedaEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl), id_whiskerRight,
      Category.id_comp] at this
    rw [← this]
    change ((yonedaEquiv (yonedaEquiv.symm el))).1 = _
    rw [Equiv.apply_symm_apply]
  exact ⟨⟨{ l := yonedaEquiv.symm el
            fac_left := pathsIntoUncurry_injective (by
              rw [pathsIntoUncurry_comp, hl, lA])
            fac_right := by rw [comp_pathsIntoStart, hl, l₀] }⟩⟩

/-- A fibration has a minimal subfibration onto which its total space retracts over the base,
by a deformation over the base that is constant on the subfibration. -/
theorem exists_minimal_retract :
    ∃ (M : E.Subcomplex) (r : E ⟶ M) (G : E ⊗ Δ[1] ⟶ E),
      M.ι ≫ r = 𝟙 _ ∧ r ≫ M.ι ≫ p = p ∧ IsMinimalKanFibration (M.ι ≫ p) ∧
      ι₀ ≫ G = 𝟙 _ ∧ ι₁ ≫ G = r ≫ M.ι ∧ M.ι ▷ Δ[1] ≫ G = fst _ _ ≫ M.ι ∧
      G ≫ p = fst _ _ ≫ p := by
  let M := minimalSubcomplex p
  have hrlp := rlp_pathsIntoStart p
  rw [← rlp_monomorphisms] at hrlp
  have := hrlp M.ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (pathsIntoConst (p := p) (M := M)) M.ι pathsIntoStart (𝟙 E) :=
    ⟨by rw [comp_pathsIntoStart, pathsIntoUncurry_const, ι₀_fst_assoc, Category.comp_id]⟩
  let G := pathsIntoUncurry sq.lift
  have g₀ : ι₀ ≫ G = 𝟙 _ := (comp_pathsIntoStart sq.lift).symm.trans sq.fac_right
  have gM : M.ι ▷ Δ[1] ≫ G = fst _ _ ≫ M.ι := by
    rw [← pathsIntoUncurry_comp, sq.fac_left, pathsIntoUncurry_const]
  have gB : G ≫ p = fst _ _ ≫ p := by
    rw [pathsIntoUncurry_comp_proj, ← Category.assoc ι₀, g₀, Category.id_comp]
  let r : E ⟶ M := Subcomplex.lift (ι₁ ≫ G) (range_ι₁_pathsIntoUncurry sq.lift)
  have hr : r ≫ M.ι = ι₁ ≫ G := Subcomplex.lift_ι _ _
  have hMr : M.ι ≫ r = 𝟙 _ := by
    rw [← cancel_mono M.ι, Category.assoc, hr, Category.id_comp, ← ι₁_comp_assoc, gM,
      ι₁_fst_assoc]
  have hrp : r ≫ M.ι ≫ p = p := by
    rw [reassoc_of% hr, gB, ι₁_fst_assoc]
  refine ⟨M, r, G, hMr, hrp, ⟨?_, ?_⟩, g₀, hr.symm, gM, gB⟩
  · rw [modelCategoryQuillen.fibration_iff]
    refine MorphismProperty.of_retract
      ({ i := Arrow.homMk M.ι (𝟙 B) (by simp)
         r := Arrow.homMk r (𝟙 B) (by simpa using hrp)
         retract := by ext <;> simp [hMr] } : RetractArrow (M.ι ≫ p) p)
      ((modelCategoryQuillen.fibration_iff p).1 inferInstance)
  · intro n a b hab
    have h' : HomotopicRel p ∂Δ[n] (a ≫ M.ι) (b ≫ M.ι) := by
      obtain ⟨H, h₀, h₁, hA, hB⟩ := hab
      refine ⟨H ≫ M.ι, ?_, ?_, ?_, ?_⟩
      · rw [reassoc_of% h₀]
      · rw [reassoc_of% h₁]
      · rw [reassoc_of% hA]
      · simpa using hB
    have key : ∀ c : Δ[n] ⟶ M, minimalRep p (c ≫ M.ι) = c ≫ M.ι := fun c => by
      refine minimalRep_of_range_le p ?_
      rw [Subcomplex.range_comp]
      exact le_trans (Subcomplex.image_le_range _ _) (Subfunctor.range_ι M).le
    rw [← cancel_mono M.ι, ← key a, ← key b]
    exact minimalRep_eq p h'

end Retract

end SSet
