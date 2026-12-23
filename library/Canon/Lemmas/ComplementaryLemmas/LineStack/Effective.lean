import Canon.Lemmas.ComplementaryLemmas.LineStack.Overlaps
import Canon.Lemmas.ComplementaryLemmas.LineStack.Trivial

/-!
# Gluing of invertible modules
-/

noncomputable section

universe w v u

open CategoryTheory Opposite Bicategory TensorProduct
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace ComplementaryLemmas.LineStack

variable {C : Type w} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}} {L : LineStack F 𝒪} {T : C} {ι : Type u} {X : ι → C}
  {f : ∀ i, X i ⟶ T} {D : F.DescentData f} {e : ∀ i, L.S (D.obj i)}
  (he : ∀ i, L.IsGenerator (e i))

theorem cocycle_transition : Overlaps.Cocycle f fun _ _ _ a b h => transition he a b h where
  self a := transition_self he a
  mul a b c hb hc := transition_mul he a b c hb hc
  map g a b h h' := map_transition he g a b h h'

variable [∀ i, Algebra (𝒪.obj (op T)) (𝒪.obj (op (X i)))] (P : Overlaps 𝒪 f) [Finite ι]
  [∀ i, Module.Flat (𝒪.obj (op T)) (𝒪.obj (op (X i)))]

include he P in
/-- Descent data with generators are effective. -/
theorem exists_iso_of_isGenerator
    (halg : ∀ i r, algebraMap (𝒪.obj (op T)) (𝒪.obj (op (X i))) r = (𝒪.map (f i).op).hom r)
    (hf : (Presieve.ofArrows X f).IsSheafFor (𝒪 ⋙ forget CommRingCat))
    (hI : ∀ I : Ideal (𝒪.obj (op T)), (∀ k, I.map (𝒪.map (f k).op).hom = ⊤) → I = ⊤) :
    ∃ x, Nonempty ((F.toDescentData f).obj x ≅ D) := by
  have ht := cocycle_transition he
  let t := fun i j (Y : C) a b h => transition (i := i) (j := j) (Y := Y) he a b h
  obtain ⟨x, ⟨γ⟩⟩ := L.exists_obj (ModuleCat.of _ (UnitCocycle.sections (P.tensor t)))
    (P.invertible_sections ht halg hf hI)
  let s (m : L.S x) : ∀ i, 𝒪.obj (op (X i)) := (γ.hom m).1
  have hs (m : L.S x) : s m ∈ UnitCocycle.sections (P.tensor t) := (γ.hom m).2
  have hex (i : ι) : ∃ φ : pull (f i) x ⟶ D.obj i, ∀ m,
      (L.sec (X i)).map φ (L.res (f i) x m) = s m i • e i := by
    obtain ⟨h, hh⟩ := L.exists_ext (f i) x (L.S (D.obj i))
      (AddMonoidHom.mk' (fun m => s m i • e i) fun m n =>
        (congrArg (fun z : UnitCocycle.sections (P.tensor t) => z.1 i • e i)
          (map_add γ.hom.hom m n)).trans (add_smul (s m i) (s n i) (e i))) fun r m =>
        (congrArg (fun z : UnitCocycle.sections (P.tensor t) => z.1 i • e i)
          (map_smul γ.hom.hom r m)).trans ((congrArg (· • e i) ((Algebra.smul_def r (s m i)).trans
            (congrArg (· * s m i) (halg i r)))).trans (mul_smul _ _ _))
    have hsurj : Function.Surjective h.hom := fun y => by
      obtain ⟨c, rfl⟩ := (he i).2 y
      have h1 := UnitCocycle.one_mem_span (P.isCocycle ht) i (P.lmul_tensor ht i)
      have hmem (c) (hc : c ∈ Submodule.span (𝒪.obj (op (X i))) ((fun s => s i) ''
          (UnitCocycle.sections (P.tensor t) : Set (∀ i, 𝒪.obj (op (X i)))))) :
          c • e i ∈ LinearMap.range h.hom := by
        refine Submodule.span_induction (p := fun c _ => c • e i ∈ LinearMap.range h.hom)
          ?_ ?_ ?_ ?_ hc
        · rintro _ ⟨s', hs', rfl⟩
          refine ⟨L.res (f i) x (γ.inv ⟨s', hs'⟩), (hh _).trans ?_⟩
          exact congrArg (fun z : UnitCocycle.sections (P.tensor t) => z.1 i • e i)
            (ConcreteCategory.congr_hom γ.inv_hom_id _)
        · exact zero_smul (𝒪.obj (op (X i))) (e i) ▸ zero_mem _
        · exact fun a b _ _ ha hb => add_smul a b (e i) ▸ add_mem ha hb
        · exact fun a b _ hb => smul_assoc a b (e i) ▸ Submodule.smul_mem _ a hb
      exact mul_one c ▸ hmem _ (Submodule.smul_mem _ c h1)
    have := L.invertible (pull (f i) x)
    have := L.invertible (D.obj i)
    obtain ⟨φ, hφ⟩ := L.exists_map (LinearEquiv.ofBijective h.hom
      (Module.Invertible.bijective_of_surjective hsurj)).toModuleIso
    exact ⟨φ, fun m => (ConcreteCategory.congr_hom hφ _).trans (hh m)⟩
  choose φ hφ using hex
  have (i : ι) : IsIso (φ i) := (L.isGroupoid (X i)).all_isIso (φ i)
  let ψ (i : ι) : pull (f i) x ≅ D.obj i := asIso (φ i)
  refine ⟨x, ⟨Pseudofunctor.DescentData.isoMk ψ fun Y q i j a b ha hb => L.hom_ext₂ fun m => ?_⟩⟩
  have hba : b ≫ f j = a ≫ f i := hb.trans ha.symm
  have h1 : (L.sec Y).map ((F.map a.op.toLoc).toFunctor.map (φ i) ≫ D.hom q a b ha hb)
      (L.res a _ (L.res (f i) x m)) = (𝒪.map b.op).hom (s m j) • L.res b _ (e j) := by
    rw [L.map_comp_apply, L.map_res, hφ, L.res_smul, map_smul, L.map_hom_res he, smul_smul]
    exact congrArg (· • _) (P.map_mul_of_mem_sections ht (hs m) a b hba)
  have h2 : (L.sec Y).map (((F.toDescentData f).obj x).hom q a b ha hb)
      (L.res a _ (L.res (f i) x m)) = L.res b _ (L.res (f j) x m) := by
    refine (L.ofObj_hom_res x q a b ha hb _).trans ?_
    rw [L.tr_res, L.mapComp'_res]
  refine h1.trans (Eq.trans ?_ (L.map_comp_apply _ _ _).symm)
  refine Eq.trans ?_ (congrArg _ h2.symm)
  refine Eq.trans ?_ (L.map_res b (φ j) _).symm
  rw [hφ, L.res_smul]

end ComplementaryLemmas.LineStack
