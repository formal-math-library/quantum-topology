import Canon.Lemmas.ComplementaryLemmas.LineStack.Prestack
import Canon.Lemmas.ComplementaryLemmas.LineStack.UnitCocycle

/-!
# Generators of invertible modules
-/

noncomputable section

universe w v u

open CategoryTheory Opposite Bicategory
open TensorProduct
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace ComplementaryLemmas.LineStack

variable {C : Type w} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}} (L : LineStack F 𝒪) {Z Y T : C}

/-- A section that generates freely. -/
def IsGenerator {x : F.obj ⟨op T⟩} (e : L.S x) : Prop :=
  Function.Bijective fun c : 𝒪.obj (op T) => c • e

variable {L}

/-- The pullback of a generator is a generator. -/
theorem IsGenerator.res {f : Y ⟶ T} {x : F.obj ⟨op T⟩} {e : L.S x} (he : L.IsGenerator e) :
    L.IsGenerator (L.res f x e) := by
  let l : L.S x ≃ₗ[𝒪.obj (op T)] 𝒪.obj (op T) :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ e) he).symm
  obtain ⟨h, hh⟩ := L.exists_form f x l.toLinearMap
  have hl (c : 𝒪.obj (op T)) : l (c • e) = c :=
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton _ _ e) he).symm_apply_apply c
  refine ⟨fun c d hcd => ?_, fun y => ?_⟩
  · have h1 : h (L.res f x e) = 1 := by
      rw [hh, ← one_smul (𝒪.obj (op T)) e]
      exact (congrArg _ (hl 1)).trans (map_one _)
    have := congrArg h hcd
    simpa only [map_smul, h1, smul_eq_mul, mul_one] using this
  · refine L.induction f x (p := fun y => ∃ c : 𝒪.obj (op Y), c • L.res f x e = y)
      ⟨0, zero_smul _ _⟩ ?_ (fun s m => ?_) y
    · rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨c + d, add_smul _ _ _⟩
    · obtain ⟨c, rfl⟩ := he.2 m
      exact ⟨s * (𝒪.map f.op).hom c, by rw [mul_smul, ← L.res_smul]⟩

/-- A section generates where some linear form is invertible on it. -/
theorem IsGenerator.of_isUnit {f : Y ⟶ T} {x : F.obj ⟨op T⟩} {n : L.S x}
    {l : L.S x →ₗ[𝒪.obj (op T)] 𝒪.obj (op T)} (h : IsUnit ((𝒪.map f.op).hom (l n))) :
    L.IsGenerator (L.res f x n) := by
  have := L.invertible x
  have hl (m : L.S x) : l n • m = l m • n := by
    have h := congrArg (TensorProduct.lift ((LinearMap.lsmul (𝒪.obj (op T)) (L.S x)).comp l))
      (Module.Invertible.tmul_comm : n ⊗ₜ[𝒪.obj (op T)] m = m ⊗ₜ n)
    exact h
  obtain ⟨v, hv⟩ := h
  obtain ⟨h, hh⟩ := L.exists_form f x l
  refine ⟨fun c d hcd => ?_, fun y => ?_⟩
  · have := congrArg h hcd
    simp only [map_smul, hh, smul_eq_mul, ← hv] at this
    exact v.isUnit.mul_right_cancel this
  · refine L.induction f x (p := fun y => ∃ c : 𝒪.obj (op Y), c • L.res f x n = y)
      ⟨0, zero_smul _ _⟩ ?_ (fun s m => ?_) y
    · rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
      exact ⟨c + d, add_smul _ _ _⟩
    · refine ⟨s * (v⁻¹.1 * (𝒪.map f.op).hom (l m)), ?_⟩
      rw [← mul_assoc, mul_smul, ← L.res_smul, ← hl, L.res_smul, ← hv, smul_smul, mul_assoc,
        v.inv_mul, mul_one]

variable (L) in
/-- Near every point some linear form has an invertible value. -/
theorem exists_notMem (x : F.obj ⟨op T⟩) (q : PrimeSpectrum (𝒪.obj (op T))) :
    ∃ (l : L.S x →ₗ[𝒪.obj (op T)] 𝒪.obj (op T)) (n : L.S x), l n ∉ q.asIdeal := by
  have := L.invertible x
  by_contra! h
  obtain ⟨w, hw⟩ := (Module.Invertible.linearEquiv (𝒪.obj (op T)) (L.S x)).surjective 1
  refine q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hw ▸ ?_))
  clear hw
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y hx hy => rw [map_add]; exact add_mem hx hy
  | tmul l n => exact h l n

variable {ι : Type u} {X : ι → C} {f : ∀ i, X i ⟶ T} {D : F.DescentData f}
  {e : ∀ i, L.S (D.obj i)} (he : ∀ i, L.IsGenerator (e i))

/-- The transition function of a descent datum with generators. -/
def transition {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (h : b ≫ f j = a ≫ f i) : 𝒪.obj (op Y) :=
  ((he j).res.2 ((L.sec Y).map (D.hom (a ≫ f i) a b rfl h) (L.res a _ (e i)))).choose

theorem map_hom_res {i j : ι} (q : Y ⟶ T) (a : Y ⟶ X i) (b : Y ⟶ X j) (ha : a ≫ f i = q)
    (hb : b ≫ f j = q) : (L.sec Y).map (D.hom q a b ha hb) (L.res a _ (e i)) =
      transition he a b (hb.trans ha.symm) • L.res b _ (e j) := by
  subst ha
  exact ((he j).res.2 _).choose_spec.symm

theorem transition_self {i : ι} (a : Y ⟶ X i) : transition he a a rfl = 1 := by
  refine (he i).res.1 ((L.map_hom_res he (a ≫ f i) a a rfl rfl).symm.trans ?_)
  rw [D.hom_self _ _ rfl]
  exact (ConcreteCategory.congr_hom ((L.sec Y).map_id _) _).trans (one_smul _ _).symm

theorem transition_mul {i j k : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (c : Y ⟶ X k)
    (hb : b ≫ f j = a ≫ f i) (hc : c ≫ f k = a ≫ f i) :
    transition he a b hb * transition he b c (hc.trans hb.symm) = transition he a c hc := by
  refine (he k).res.1 (Eq.trans ?_ (L.map_hom_res he (a ≫ f i) a c rfl hc))
  rw [← D.hom_comp (a ≫ f i) a b c rfl hb hc, L.map_comp_apply, L.map_hom_res he, map_smul,
    L.map_hom_res he]
  exact mul_smul _ _ _

theorem map_transition (g : Z ⟶ Y) {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (h : b ≫ f j = a ≫ f i) (h' : (g ≫ b) ≫ f j = (g ≫ a) ≫ f i) :
    (𝒪.map g.op).hom (transition he a b h) = transition he (g ≫ a) (g ≫ b) h' := by
  refine (he j).res.1 (Eq.trans ?_ (L.map_hom_res he ((g ≫ a) ≫ f i) (g ≫ a) (g ≫ b) rfl h'))
  have ha : a.op.toLoc ≫ g.op.toLoc = (g ≫ a).op.toLoc := rfl
  have hb : b.op.toLoc ≫ g.op.toLoc = (g ≫ b).op.toLoc := rfl
  have h1 : (L.sec Z).map ((F.map g.op.toLoc).toFunctor.map (D.hom (a ≫ f i) a b rfl h))
      (L.res g _ (L.res a _ (e i))) =
      (𝒪.map g.op).hom (transition he a b h) • L.res g _ (L.res b _ (e j)) := by
    rw [L.map_res, L.map_hom_res he, L.res_smul]
  rw [← D.pullHom_hom g (a ≫ f i) ((g ≫ a) ≫ f i) (Category.assoc _ _ _).symm a b rfl h (g ≫ a)
    (g ≫ b) rfl rfl, pullHom, L.map_comp_apply, L.map_comp_apply, L.mapComp'_res ha, h1, map_smul]
  exact congrArg _ (L.tr_res hb (e j)).symm

end ComplementaryLemmas.LineStack
