import Canon.Bridge.Proofs.InfinityCat.CatLimits.CellInduction
import Canon.Bridge.Proofs.InfinityCat.CatLimits.ConeFibreRestriction
import Canon.Lemmas.InfinityCat.CatLimits.CylinderGluing
import Canon.Lemmas.InfinityCat.CoherentQuasiHorn
import Canon.Lemmas.InfinityCat.KanFibrationIsofibration

/-!
# Cones with a given apex, as a functor of the shape

For a diagram `p` and a vertex `x` of a quasicategory, the cones with apex `x` over the
restriction of `p` to a simplicial set over the shape form a Kan complex.  This depends
contravariantly on the simplicial set over the shape, it is glued from its values on simplices,
and restriction along a monomorphism is a Kan fibration.

## Main definitions and results

* `InfinityCat.CatLimits.coneFibreFunctor`
* `InfinityCat.CatLimits.isGluedOnSimplices_coneFibreFunctor`
* `InfinityCat.CatLimits.fibration_coneFibreFunctor_map`
* `InfinityCat.CatLimits.isIsofibration_coneFibreFunctor_map`

See more: Lurie, *Higher topos theory*, Proposition 4.2.1.6.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace InfinityCat.CatLimits

variable {K : SSet.{v}} {X : SSet.{max u v}} (p : SSet.uliftFunctor.{max u v, v}.obj K ⟶ X)
  (x : X _⦋0⦌)

/-- The diagram on a simplicial set over the shape. -/
noncomputable abbrev restrictedDiagram (L : Over K) :
    SSet.uliftFunctor.{max u v, v}.obj L.left ⟶ X :=
  SSet.uliftFunctor.{max u v, v}.map L.hom ≫ p

theorem uliftMap_comp_restrictedDiagram {L L' : Over K} (g : L' ⟶ L) :
    SSet.uliftFunctor.{max u v, v}.map g.left ≫ restrictedDiagram p L =
      restrictedDiagram p L' := by
  rw [restrictedDiagram, ← Functor.map_comp_assoc, Over.w]

theorem exists_fibreObj (L : Over K) :
    ∃ S : SSet.{max u v}, S = (coneFibre.{max u v} (restrictedDiagram p L) x : SSet.{max u v}) :=
  ⟨_, rfl⟩

/-- The space of cones with apex `x` over the restricted diagram, kept from unfolding: it is used
through its inclusion in all cones. -/
noncomputable def fibreObj (L : Over K) : SSet.{max u v} :=
  (exists_fibreObj p x L).choose

theorem fibreObj_eq (L : Over K) :
    fibreObj p x L = (coneFibre.{max u v} (restrictedDiagram p L) x : SSet.{max u v}) :=
  (exists_fibreObj p x L).choose_spec

/-- The inclusion of the cones with apex `x` in all cones. -/
noncomputable def fibreι (L : Over K) :
    fibreObj p x L ⟶ coneSpace.{max u v} (restrictedDiagram p L) :=
  eqToHom (fibreObj_eq p x L) ≫ Subcomplex.ι _

instance mono_fibreι (L : Over K) : Mono (fibreι p x L) :=
  mono_comp _ _

/-- Restriction of cones with apex `x` between objects over the shape. -/
noncomputable def restrictFibre {L L' : Over K} (g : L' ⟶ L) : fibreObj p x L ⟶ fibreObj p x L' :=
  eqToHom (fibreObj_eq p x L) ≫
    coneFibreMap.{max u v} x (SSet.uliftFunctor.{max u v, v}.map g.left)
      (uliftMap_comp_restrictedDiagram p g) ≫ eqToHom (fibreObj_eq p x L').symm

/-- Restriction of cones with apex `x`, among all cones. -/
theorem restrictFibre_ι {L L' : Over K} (g : L' ⟶ L) :
    restrictFibre p x g ≫ fibreι p x L' =
      fibreι p x L ≫ SSet.coneRestrict.{max u v} (SSet.uliftFunctor.{max u v, v}.map g.left)
        (uliftMap_comp_restrictedDiagram p g) := by
  simp only [restrictFibre, fibreι, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  exact congrArg (_ ≫ ·) (coneFibreMap_ι x _ _)

theorem restrictFibre_id (L : Over K) : restrictFibre p x (𝟙 L) = 𝟙 (fibreObj p x L) := by
  unfold restrictFibre
  simp only [Over.id_left, CategoryTheory.Functor.map_id]
  refine Eq.trans (congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) (coneFibreMap_id x _)) ?_
  simp

theorem restrictFibre_comp {L L' L'' : Over K} (g : L' ⟶ L) (h : L'' ⟶ L') :
    restrictFibre p x (h ≫ g) = restrictFibre p x g ≫ restrictFibre p x h := by
  unfold restrictFibre
  simp only [Over.comp_left, Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (coneFibreMap_comp x _ _ _ _).symm).trans
    (Category.assoc _ _ _))

/-- The apex map of a family of cones with apex `x`. -/
theorem comp_fibreι_snd {L : Over K} {W : SSet.{max u v}} (f : W ⟶ fibreObj p x L) :
    (f ≫ fibreι p x L) ≫ pullback.snd _ _ = const x :=
  (congrArg (· ≫ _) (Category.assoc f (eqToHom (fibreObj_eq p x L)) _).symm).trans <|
  (comp_coneFibre_ι_snd _).trans
    ((congrArg (_ ≫ ·) ((Equiv.symm_apply_eq _).2 (yonedaEquiv_const x).symm)).trans
      (comp_const _ _))

/-- The cones with apex `x` over the restricted diagram, as the value of the functor of shapes. -/
noncomputable def toFibreObj (L : Over K) :
    (coneFibre.{max u v} (restrictedDiagram p L) x : SSet.{max u v}) ⟶ fibreObj p x L :=
  eqToHom (fibreObj_eq p x L).symm

instance isIso_toFibreObj (L : Over K) : IsIso (toFibreObj p x L) :=
  inferInstanceAs (IsIso (eqToHom (fibreObj_eq p x L).symm))

theorem toFibreObj_ι (L : Over K) :
    toFibreObj p x L ≫ fibreι p x L = Subcomplex.ι _ := by
  simp [toFibreObj, fibreι]

/-- A family of cones with apex `x`, as a map to the cones with apex `x`. -/
noncomputable def liftFibre {L : Over K} {W : SSet.{max u v}}
    (l : W ⟶ coneSpace.{max u v} (restrictedDiagram p L)) (hl : l ≫ pullback.snd _ _ = const x) :
    W ⟶ fibreObj p x L :=
  Subcomplex.lift l (range_le_coneFibre _ (hl.trans ((comp_const _ _).symm.trans
    (congrArg (_ ≫ ·) ((Equiv.symm_apply_eq _).2 (yonedaEquiv_const x).symm).symm)))) ≫
    eqToHom (fibreObj_eq p x L).symm

theorem liftFibre_ι {L : Over K} {W : SSet.{max u v}}
    (l : W ⟶ coneSpace.{max u v} (restrictedDiagram p L)) (hl : l ≫ pullback.snd _ _ = const x) :
    liftFibre p x l hl ≫ fibreι p x L = l := by
  simp [liftFibre, fibreι]

/-- The cones with apex `x` form a Kan complex. -/
theorem kanComplex_fibreObj [Quasicategory X] (L : Over K) : KanComplex (fibreObj p x L) :=
  (fibreObj_eq p x L).symm ▸ kanComplex_coneFibre x (restrictedDiagram p L)

/-- Restriction of cones with a given apex along a monomorphism of shapes is a Kan fibration. -/
theorem fibration_restrictFibre [Quasicategory X] {L L' : Over K} (g : L' ⟶ L) [Mono g.left] :
    Fibration (restrictFibre p x g) := by
  have := fun m => (NatTrans.mono_iff_mono_app g.left).1 inferInstance m
  have : ∀ m, Mono ((SSet.uliftFunctor.{max u v, v}.map g.left).app m) := fun m =>
    (mono_iff_injective _).2 fun a b h =>
      ULift.ext _ _ ((mono_iff_injective (g.left.app m)).1 (this m) (congrArg ULift.down h))
  have := NatTrans.mono_of_mono_app (SSet.uliftFunctor.{max u v, v}.map g.left)
  have := fibration_coneFibreMap x (SSet.uliftFunctor.{max u v, v}.map g.left)
    (uliftMap_comp_restrictedDiagram p g)
  unfold restrictFibre
  infer_instance

/-- The deformation of a lifted simplex towards its first vertex. -/
def simplexRetract (n : ℕ) :
    SSet.uliftFunctor.{max u v, v}.obj (Δ[n] : SSet.{v}) ⊗ (Δ[1] : SSet.{max u v}) ⟶
      SSet.uliftFunctor.{max u v, v}.obj (Δ[n] : SSet.{v}) where
  app d := ↾fun z => ULift.up (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun k =>
        if stdSimplex.asOrderHom z.2 k = 0 then 0 else stdSimplex.asOrderHom z.1.down k
      monotone' := fun k l hkl => by
        have ht := (stdSimplex.asOrderHom z.2).monotone hkl
        dsimp only
        split_ifs with hk hl hl
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (ht.trans_eq hl) (Fin.zero_le _)) hk
        · exact (stdSimplex.asOrderHom z.1.down).monotone hkl }))
  naturality _ _ _ := rfl

/-- Restriction of cones with a given apex from a simplex to its first vertex is a weak
equivalence, as the simplex deforms to this vertex. -/
theorem isWeakEquivalence_restrictFibre_firstVertex [Quasicategory X] {n : ℕ}
    (s : (Δ[n] : SSet.{v}) ⟶ K) :
    Canon.IsWeakEquivalence (restrictFibre p x
      (Over.homMk (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) :
        Over.mk (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) ≫ s) ⟶ Over.mk s)) := by
  let v₀ : (Δ[0] : SSet.{v}) ⟶ Δ[n] := SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
  let j := SSet.uliftFunctor.{max u v, v}.map v₀
  have : Mono j := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun m => (mono_iff_injective _).2 ?_
    exact fun a b _ => ULift.ext _ _ (eq_of_stdSimplex_zero _ _)
  have hmem : ∀ {d : SimplexCategoryᵒᵖ}
      (a : (SSet.uliftFunctor.{max u v, v}.obj (Δ[n] : SSet.{v})).obj d),
      a ∈ (Subcomplex.range j).obj d ↔ ∀ l, stdSimplex.asOrderHom a.down l = 0 := by
    refine fun {d} a => ⟨?_, fun ha => ?_⟩
    · rintro ⟨z, rfl⟩ l
      rfl
    · exact ⟨⟨stdSimplex.objMk (OrderHom.const _ 0)⟩,
        ULift.ext _ _ (SSet.stdSimplex.ext _ _ fun l => (ha l).symm)⟩
  refine (Canon.IsWeakEquivalence.of_isIso _).comp ((Canon.IsWeakEquivalence.of_rlp
    (rlp_coneFibreMap_of_deformation_range x j (simplexRetract n) ?_ ?_ _)).comp
      (Canon.IsWeakEquivalence.of_isIso _))
  · ext d a
    refine ULift.ext _ _ (SSet.stdSimplex.ext _ _ fun l => ?_)
    change (if (1 : Fin 2) = 0 then 0 else stdSimplex.asOrderHom a.down l) = _
    exact if_neg (by decide)
  · intro d ⟨a, t⟩ hat
    refine (hmem _).2 fun l => ?_
    change (if stdSimplex.asOrderHom t l = 0 then 0 else stdSimplex.asOrderHom a.down l) = 0
    split_ifs with hl
    · rfl
    rcases hat with ⟨-, ht⟩ | ⟨ha, -⟩
    · refine absurd (Set.eq_univ_of_forall fun k => ?_) ht
      rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl ⟨l, Fin.eq_one_of_ne_zero _ hl⟩
    · exact (hmem a).1 ha l

/-- The cones with a given apex, as a functor of the simplicial set over the shape. -/
noncomputable def coneFibreFunctor : (Over K)ᵒᵖ ⥤ SSet.{max u v} where
  obj L := fibreObj p x L.unop
  map g := restrictFibre p x g.unop
  map_id L := restrictFibre_id p x L.unop
  map_comp g h := restrictFibre_comp p x g.unop h.unop

/-- Restriction of cones with apex `x`, among all cones. -/
theorem coneFibreFunctor_map_ι {L L' : Over K} (g : L' ⟶ L) :
    (coneFibreFunctor p x).map g.op ≫ fibreι p x L' =
      fibreι p x L ≫ SSet.coneRestrict.{max u v} (SSet.uliftFunctor.{max u v, v}.map g.left)
        (uliftMap_comp_restrictedDiagram p g) :=
  restrictFibre_ι p x g

section Glue

variable {W : SSet.{max u v}}

/-- The legs of a family of cones with apex `x`. -/
noncomputable def fibreCylinder {L : Over K} (f : W ⟶ (coneFibreFunctor p x).obj (op L)) :
    (W ⊗ SSet.uliftFunctor.{max u v, v}.obj L.left) ⊗ Δ[1] ⟶ X :=
  coneSpaceCylinder (f ≫ (fibreι p x L))

variable {p x}

/-- Families of cones with apex `x` with the same legs are equal. -/
theorem coneFibre_hom_ext {L : Over K} {f f' : W ⟶ (coneFibreFunctor p x).obj (op L)}
    (h : fibreCylinder p x f = fibreCylinder p x f') : f = f' :=
  (cancel_mono (fibreι p x L)).1 <|
    coneSpace_hom_ext_cylinder h ((comp_fibreι_snd (p := p) (x := x) f).trans
      (comp_fibreι_snd (p := p) (x := x) f').symm)

/-- The legs of a restricted family of cones with apex `x`. -/
theorem fibreCylinder_comp_map {L L' : Over K} (f : W ⟶ (coneFibreFunctor p x).obj (op L))
    (g : L' ⟶ L) :
    fibreCylinder p x (f ≫ (coneFibreFunctor p x).map g.op) =
      (W ◁ SSet.uliftFunctor.{max u v, v}.map g.left) ▷ Δ[1] ≫ fibreCylinder p x f := by
  refine Eq.trans (congrArg coneSpaceCylinder ?_)
    (coneSpaceCylinder_comp_coneRestrict (SSet.uliftFunctor.{max u v, v}.map g.left)
      (uliftMap_comp_restrictedDiagram p g) (f ≫ (fibreι p x L)))
  exact (Category.assoc _ _ _).trans
    ((congrArg (f ≫ ·) (coneFibreFunctor_map_ι p x g)).trans (Category.assoc _ _ _).symm)

/-- Legs that start at `x` and end at the diagram are those of a family of cones. -/
theorem exists_fibreCylinder_eq {L : Over K}
    (H : (W ⊗ SSet.uliftFunctor.{max u v, v}.obj L.left) ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ H = fst _ _ ≫ const x) (h₁ : ι₁ ≫ H = snd _ _ ≫ restrictedDiagram p L) :
    ∃ f : W ⟶ (coneFibreFunctor p x).obj (op L), fibreCylinder p x f = H := by
  obtain ⟨l, hl, hlx⟩ := exists_coneSpaceCylinder_eq H (const x) h₀ h₁
  exact ⟨liftFibre p x l hlx, (congrArg coneSpaceCylinder (liftFibre_ι p x l hlx)).trans hl⟩

end Glue

/-- The cones with a given apex are glued from simplices. -/
theorem isGluedOnSimplices_coneFibreFunctor : IsGluedOnSimplices (coneFibreFunctor p x) := by
  intro W L f hf
  let c (n : ℕ) (t : Δ[n] ⟶ L.left) :
      (W ⊗ SSet.uliftFunctor.{max u v, v}.obj Δ[n]) ⊗ Δ[1] ⟶ X :=
    fibreCylinder p x (L := Over.mk (t ≫ L.hom)) (f n t)
  have hc (m n : ℕ) (θ : (Δ[m] : SSet.{v}) ⟶ Δ[n]) (t : Δ[n] ⟶ L.left) :
      c m (θ ≫ t) = (W ◁ SSet.uliftFunctor.{max u v, v}.map θ) ▷ Δ[1] ≫ c n t :=
    (congrArg (fibreCylinder p x (L := Over.mk ((θ ≫ t) ≫ L.hom))) (hf m n θ t)).symm.trans
      (fibreCylinder_comp_map _ _)
  obtain ⟨H, key⟩ := exists_cylinder_glue c hc
  have hend₀ : ι₀ ≫ H = fst _ _ ≫ const x := product_hom_ext_simplices fun n t => by
    rw [← ι₀_comp_assoc, key, whiskerLeft_fst_assoc]
    exact (ι₀_coneSpaceCylinder _).trans
      (congrArg (fst _ _ ≫ ·) (comp_fibreι_snd (p := p) (x := x) (f n t)))
  have hend₁ : ι₁ ≫ H = snd _ _ ≫ restrictedDiagram p L := product_hom_ext_simplices fun n t => by
    rw [← ι₁_comp_assoc, key, whiskerLeft_snd_assoc, ← Functor.map_comp_assoc]
    exact ι₁_coneSpaceCylinder _
  obtain ⟨g, hg⟩ := exists_fibreCylinder_eq H hend₀ hend₁
  have hr (n : ℕ) (t : Δ[n] ⟶ L.left) (g' : W ⟶ (coneFibreFunctor p x).obj (op L)) :
      fibreCylinder p x (g' ≫ (coneFibreFunctor p x).map
          (Over.homMk t : Over.mk (t ≫ L.hom) ⟶ L).op) =
        (W ◁ SSet.uliftFunctor.{max u v, v}.map t) ▷ Δ[1] ≫ fibreCylinder p x g' :=
    fibreCylinder_comp_map g' _
  refine ⟨g, fun n t => coneFibre_hom_ext ((hr n t g).trans ((congrArg _ hg).trans (key n t))),
    fun g' hg' => coneFibre_hom_ext (cylinder_hom_ext_simplices fun n t => ?_)⟩
  rw [hg, key, ← hr]
  exact congrArg (fibreCylinder p x (L := Over.mk (t ≫ L.hom))) (hg' n t)

section Kan

variable [Quasicategory X]

instance kanComplex_coneFibreFunctor_obj (L : (Over K)ᵒᵖ) :
    KanComplex ((coneFibreFunctor p x).obj L) :=
  kanComplex_fibreObj p x L.unop

/-- Restriction of cones with a given apex along a monomorphism of shapes is a Kan fibration. -/
theorem fibration_coneFibreFunctor_map {L L' : Over K} (g : L' ⟶ L) [Mono g.left] :
    Fibration ((coneFibreFunctor p x).map g.op) :=
  fibration_restrictFibre p x g

/-- Restriction of cones with a given apex along a monomorphism of shapes is an isofibration. -/
theorem isIsofibration_coneFibreFunctor_map {L L' : Over K} (g : L' ⟶ L) [Mono g.left] :
    InfinityCat.IsIsofibration ((coneFibreFunctor p x).map g.op) :=
  have := fibration_coneFibreFunctor_map p x g
  isIsofibration_of_fibration _

/-- Restriction of cones with a given apex from a simplex to its first vertex is a weak
equivalence. -/
theorem isWeakEquivalence_coneFibreFunctor_map_firstVertex {n : ℕ}
    (s : (Δ[n] : SSet.{v}) ⟶ K) :
    Canon.IsWeakEquivalence ((coneFibreFunctor p x).map
      (Over.homMk (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) :
        Over.mk (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0) ≫ s) ⟶ Over.mk s).op) :=
  isWeakEquivalence_restrictFibre_firstVertex p x s

end Kan

end InfinityCat.CatLimits
