import Canon.Lemmas.ComplementaryLemmas.LineStack.Sheaf

/-!
# Maps of invertible modules glue
-/

noncomputable section

universe w v u

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace ComplementaryLemmas.LineStack

variable {C : Type w} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  {𝒪 : Cᵒᵖ ⥤ CommRingCat.{u}} (L : LineStack F 𝒪) {Z Y T : C}

theorem map_comp_apply {x y z : F.obj ⟨op T⟩} (φ : x ⟶ y) (ψ : y ⟶ z) (m : L.S x) :
    (L.sec T).map (φ ≫ ψ) m = (L.sec T).map ψ ((L.sec T).map φ m) :=
  ConcreteCategory.congr_hom ((L.sec T).map_comp φ ψ) m

theorem mapComp'_hom_injective {g : Z ⟶ Y} {f : Y ⟶ T} {k : Z ⟶ T}
    (hk : f.op.toLoc ≫ g.op.toLoc = k.op.toLoc) {x : F.obj ⟨op T⟩} : Function.Injective
      ((L.sec Z).map ((F.mapComp' f.op.toLoc g.op.toLoc k.op.toLoc hk).hom.toNatTrans.app x)) := by
  have h : IsIso ((L.sec Z).map
      ((F.mapComp' f.op.toLoc g.op.toLoc k.op.toLoc hk).hom.toNatTrans.app x)) := inferInstance
  exact ((ConcreteCategory.isIso_iff_bijective _).1 h).1

variable {ι : Type*} {X : ι → C} {f : ∀ i, X i ⟶ T}

/-- The transition isomorphisms of the descent datum of an object, on sections. -/
theorem ofObj_hom_res (x : F.obj ⟨op T⟩) ⦃i j : ι⦄ (q : Y ⟶ T) (a : Y ⟶ X i) (b : Y ⟶ X j)
    (ha : a ≫ f i = q) (hb : b ≫ f j = q) (y : L.S (pull (f i) x)) :
    (L.sec Y).map (((F.toDescentData f).obj x).hom q a b ha hb) (L.res a _ y) =
      (L.sec Y).map ((F.mapComp' (f j).op.toLoc b.op.toLoc q.op.toLoc (by
        rw [← hb]; rfl)).hom.toNatTrans.app x) (L.tr (by rw [← ha]; rfl) y) :=
  L.map_comp_apply _ _ _

/-- A map of descent data comes from a map of sections. -/
theorem exists_linear (hf : (Presieve.ofArrows X f).IsSheafFor (𝒪 ⋙ forget CommRingCat))
    {x y : F.obj ⟨op T⟩} (φ : (F.toDescentData f).obj x ⟶ (F.toDescentData f).obj y)
    (g : ∀ i, pull (f i) x ⟶ pull (f i) y) (hg : ∀ i, g i = φ.hom i) :
    ∃ h : L.S x ⟶ L.S y, ∀ i m,
      L.res (f i) y (h m) = (L.sec (X i)).map (g i) (L.res (f i) x m) := by
  choose h hh hh' using fun m => L.existsUnique_section hf y
    (fun i => (L.sec (X i)).map (g i) (L.res (f i) x m)) fun i j Y a b q ha hb => by
      have ha' : a ≫ f i = q := congrArg (fun q => q.as.unop) ha
      have hb' : b ≫ f j = q := congrArg (fun q => q.as.unop) hb
      have h := (L.map_comp_apply _ _ _).symm.trans ((congrArg (fun g => (L.sec Y).map g
        (L.res a _ (L.res (f i) x m))) (φ.comm q a b ha' hb')).trans (L.map_comp_apply _ _ _))
      rw [← hg, ← hg] at h
      refine L.mapComp'_hom_injective hb (((L.ofObj_hom_res y q a b ha' hb' _).symm.trans
        (congrArg _ (L.map_res a (g i) _).symm)).trans (h.trans ?_))
      refine ((congrArg _ ((L.ofObj_hom_res x q a b ha' hb' _).trans ?_)).trans
        (L.map_res b (g j) _)).trans (L.map_hom_tr hb _).symm
      rw [L.tr_res, L.mapComp'_res]
  have hadd m n : h (m + n) = h m + h n := (hh' (m + n) _ fun i => by
    rw [L.res_add, hh, hh, L.res_add, map_add]).symm
  have hsmul (r : 𝒪.obj (op T)) m : h (r • m) = r • h m := (hh' (r • m) _ fun i => by
    rw [L.res_smul, hh, L.res_smul, map_smul]).symm
  exact ⟨ModuleCat.ofHom { toFun := h, map_add' := hadd, map_smul' := hsmul }, fun i m => hh m i⟩

/-- Sections are determined by their pullbacks along a family for which the functions form a
sheaf. -/
theorem section_ext (hf : (Presieve.ofArrows X f).IsSheafFor (𝒪 ⋙ forget CommRingCat))
    {x : F.obj ⟨op T⟩} {m n : L.S x} (h : ∀ i, L.res (f i) x m = L.res (f i) x n) : m = n :=
  (L.existsUnique_section hf x (fun i => L.res (f i) x n) fun i j Y a b q ha hb => by
    rw [L.tr_res, L.tr_res]).unique h fun _ => rfl

include L in
/-- Morphisms of invertible modules satisfy descent for the families for which the functions form a
sheaf. -/
theorem nonempty_fullyFaithful
    (hf : (Presieve.ofArrows X f).IsSheafFor (𝒪 ⋙ forget CommRingCat)) :
    Nonempty (F.toDescentData f).FullyFaithful := by
  refine (Functor.FullyFaithful.nonempty_iff_map_bijective _).2 fun x y =>
    ⟨fun φ ψ h => ?_, fun φ => ?_⟩
  · have := L.faithful T
    refine (L.sec T).map_injective (ModuleCat.hom_ext (LinearMap.ext fun m => L.section_ext hf
      fun i => (L.map_res (f i) φ m).symm.trans (Eq.trans ?_ (L.map_res (f i) ψ m))))
    exact congrArg (fun g => (L.sec (X i)).map g (L.res (f i) x m))
      (congrArg (fun g => Pseudofunctor.DescentData.Hom.hom g i) h)
  · have := fun i => L.isGroupoid (X i)
    let e := Pseudofunctor.DescentData.isoMk (fun i => asIso (φ.hom i)) φ.comm
    obtain ⟨h, hh⟩ := L.exists_linear hf φ φ.hom fun _ => rfl
    obtain ⟨h', hh'⟩ := L.exists_linear hf e.inv e.inv.hom fun _ => rfl
    have hinv (i : ι) (m : L.S (pull (f i) x)) :
        (L.sec (X i)).map (e.inv.hom i) ((L.sec (X i)).map (φ.hom i) m) = m :=
      (L.map_comp_apply _ _ _).symm.trans ((congrArg (fun g => (L.sec (X i)).map g m)
        (IsIso.hom_inv_id (φ.hom i))).trans
          (ConcreteCategory.congr_hom ((L.sec (X i)).map_id _) m))
    have hinv' (i : ι) (m : L.S (pull (f i) y)) :
        (L.sec (X i)).map (φ.hom i) ((L.sec (X i)).map (e.inv.hom i) m) = m :=
      (L.map_comp_apply _ _ _).symm.trans ((congrArg (fun g => (L.sec (X i)).map g m)
        (IsIso.inv_hom_id (φ.hom i))).trans
          (ConcreteCategory.congr_hom ((L.sec (X i)).map_id _) m))
    obtain ⟨ψ, hψ⟩ := L.exists_map (Iso.mk h h'
      (ModuleCat.hom_ext (LinearMap.ext fun m => L.section_ext hf fun i =>
        (hh' i (h m)).trans ((congrArg _ (hh i m)).trans (hinv i _))))
      (ModuleCat.hom_ext (LinearMap.ext fun m => L.section_ext hf fun i =>
        (hh i (h' m)).trans ((congrArg _ (hh' i m)).trans (hinv' i _)))))
    refine ⟨ψ, Pseudofunctor.DescentData.hom_ext fun i => L.hom_ext fun m => ?_⟩
    exact (L.map_res (f i) ψ m).trans
      ((congrArg _ (ConcreteCategory.congr_hom hψ m)).trans (hh i m))

end ComplementaryLemmas.LineStack
