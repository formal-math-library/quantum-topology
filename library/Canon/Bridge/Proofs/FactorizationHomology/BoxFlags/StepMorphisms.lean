import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.TargetLabel
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.Ulift
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Product
import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Families of morphisms of little cubes as maps with fixed vertices

The singular simplices of the families of morphisms along a chain of pointed sets are the product
of the spaces of morphisms, and so map to the maps out of `Δ[k]` with fixed vertices by a weak
equivalence, a section up to equality of the arrows between consecutive vertices.  The chain under
a family of morphisms has the maps of pointed sets of the morphisms.

## Main results

* `FactorizationHomology.ChainLevels.exists_isWeakEquivalence_stepsToFixed`
* `FactorizationHomology.ChainLevels.label_eq_iff_of_steps`
-/

open CategoryTheory SSet Simplicial Opposite MonoidalCategory MonoidalClosed InfinityCat Limits
open CategoryTheory.SimplicialNerve.HornFilling (pt le_of_chain)
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat.LittleCubesOperad

variable {n : ℕ}

theorem objEquiv_id_apply (i : Fin 2) :
    (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objEquiv.symm (𝟙 (⦋1⦌ : SimplexCategory)) :
      (Δ[1] : SSet.{0}) _⦋1⦌)).toOrderHom i = i :=
  rfl

/-- A degeneracy of a vertex of morphisms is constant. -/
theorem map_map_const_vertex {a b : CubeFam n} (w : (SimplicialCategory.sHom a b) _⦋0⦌)
    {L : SimplexCategoryᵒᵖ} (g : L.unop ⟶ ⦋1⦌) :
    (SimplicialCategory.sHom a b).map g.op
        ((SimplicialCategory.sHom a b).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w) =
      CoherentNerve.constSimplex (TopCat.toSSetObj₀Equiv w : a ⟶ b) L := by
  unfold CoherentNerve.constSimplex
  rw [CubeFam.homEquiv'_eq, ← Functor.map_comp_apply]
  refine Eq.trans ?_ (congrArg _ (Equiv.symm_apply_apply _ _).symm)
  exact congrArg (fun g => (SimplicialCategory.sHom a b).map g w)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- The cylinder of the space of morphisms at a morphism is its edge. -/
theorem homCylinder_edge {a b : ℕ}
    (h : (coneSlice.homSpace (C := CubeFam n) (vertex n a) (vertex n b)) _⦋0⦌) :
    (coneSlice.homCylinder (C := CubeFam n) (vertex n a) (vertex n b)).app (op ⦋1⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 _),
          (coneSlice.homSpace (C := CubeFam n) (vertex n a) (vertex n b)).map
            (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op h) =
      edge (TopCat.toSSetObj₀Equiv h.down : CubeFam.Hom n a b) := by
  let f : CubeFam.Hom n a b := TopCat.toSSetObj₀Equiv h.down
  let F : ComposableArrows (CubeFam n) 1 :=
    ComposableArrows.mk₁ (X₀ := (a : CubeFam n)) (X₁ := (b : CubeFam n)) f
  let t : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let s := (coneSlice.homSpace (C := CubeFam n) (vertex n a) (vertex n b)).map
    (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op h
  have hobj : ∀ i : Fin 2, coneSlice.ends (C := CubeFam n) a b i = F.obj i := fun i => by
    fin_cases i <;> rfl
  refine coneSlice.simplex_ext (C := CubeFam n) (fun i =>
    (coneSlice.homCylinder_obj (C := CubeFam n) (x := vertex n a) (y := vertex n b) t s i).trans
      (hobj i)) fun i j L p => ?_
  have hij : i ≤ j := le_of_chain p
  show _ ≍ CoherentNerve.constSimplex (F.map (homOfLE hij)) L
  by_cases e : i = j
  · subst e
    refine (coneSlice.value_homCylinder_of_eq t s rfl p).trans ?_
    have hid : F.map (homOfLE hij) = 𝟙 _ := F.map_id i
    rw [hid, CoherentNerve.constSimplex_id]
    exact coneSlice.sId_heq (hobj i)
  · rcases (FactorizationHomology.ChainLevels.Crossing.zero_or_one i) with rfl | rfl <;>
      rcases (FactorizationHomology.ChainLevels.Crossing.zero_or_one j) with rfl | rfl
    · exact absurd rfl e
    rotate_left
    · exact absurd hij (by decide)
    · exact absurd rfl e
    have hg : ∀ q, (⟨(0 : Fin 2)⟩ : ULift.{0} (Fin 2)) ∈ (p.obj q).I := fun q => (p.obj q).left
    have hc := coneSlice.value_homCylinder_cross (C := CubeFam n) (x := vertex n a)
      (y := vertex n b) (m := op ⦋1⦌) t s (objEquiv_id_apply 0) (objEquiv_id_apply 1) p
      (SimplexCategory.const L.unop ⦋1⦌ (0 : Fin 2))
      (fun q => ⟨hg q, objEquiv_id_apply 0⟩)
      (fun q c _ hc' => ((objEquiv_id_apply c).symm.trans hc').le)
    exact hc.trans (heq_of_eq (map_map_const_vertex (a := (a : CubeFam n)) (b := (b : CubeFam n))
      h.down (SimplexCategory.const L.unop ⦋1⦌ (0 : Fin 2))))

end InfinityCat.LittleCubesOperad

namespace FactorizationHomology.ChainLevels

variable {n k : ℕ} {x : ComposableArrows FinPtd.{0} k}

variable (n x) in
/-- The morphism at a step of a family, in the space of maps. -/
def stepProj (r : Fin k) : TopCat.toSSet.obj (TopCat.of (stepHoms n x)) ⟶
    coneSlice.homSpace (C := CubeFam n) (verts n x r.castSucc) (verts n x r.succ) where
  app l := ↾fun s => ULift.up ((TopCat.toSSet.map
    (TopCat.ofHom ⟨fun h : stepHoms n x => h r, continuous_apply r⟩)).app l s)
  naturality _ _ _ := rfl

variable (n x) in
/-- The singular simplices of families of morphisms are those of the morphisms. -/
theorem isIso_pi_stepProj : IsIso (Pi.lift (stepProj n x)) := by
  let K : Fin k → SSet.{0} := fun r =>
    coneSlice.homSpace (C := CubeFam n) (verts n x r.castSucc) (verts n x r.succ)
  let inv : ∏ᶜ K ⟶ TopCat.toSSet.obj (TopCat.of (stepHoms n x)) :=
    { app := fun l => ↾fun p => ((TopCat.of (stepHoms n x)).toSSetObjEquiv l).symm
        ⟨fun u r => TopCat.toSSetObjEquiv (TopCat.of (CubeFam.Hom n (x.obj r.castSucc).card (x.obj r.succ).card)) l
          ((Pi.π K r).app l p).down u, continuous_pi fun r =>
            (TopCat.toSSetObjEquiv (TopCat.of (CubeFam.Hom n (x.obj r.castSucc).card (x.obj r.succ).card)) l
              ((Pi.π K r).app l p).down).continuous⟩
      naturality := fun l l' g => ConcreteCategory.hom_ext _ _ fun p =>
        ((TopCat.of (stepHoms n x)).toSSetObjEquiv l').injective (ContinuousMap.ext fun u =>
          funext fun r => by
            show TopCat.toSSetObjEquiv (TopCat.of (CubeFam.Hom n (x.obj r.castSucc).card
              (x.obj r.succ).card)) l' ((Pi.π K r).app l' ((∏ᶜ K).map g p)).down u = _
            rw [NatTrans.naturality_apply (Pi.π K r)]
            rfl) }
  refine ⟨inv, SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun s =>
    ((TopCat.of (stepHoms n x)).toSSetObjEquiv l).injective (ContinuousMap.ext fun u =>
      funext fun r => ?_), Pi.hom_ext _ _ fun r => ?_⟩
  · show TopCat.toSSetObjEquiv (TopCat.of (CubeFam.Hom n (x.obj r.castSucc).card (x.obj r.succ).card)) l
      ((Pi.π K r).app l ((Pi.lift (stepProj n x)).app l s)).down u = _
    rw [← NatTrans.comp_app_apply, Pi.lift_π]
    rfl
  · rw [Category.assoc, Pi.lift_π, Category.id_comp]
    exact SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => rfl

variable (n x) in
/-- **Families of morphisms as maps with fixed vertices**: a weak equivalence whose arrows between
consecutive vertices are those of the morphisms, by the cylinders. -/
theorem exists_isWeakEquivalence_stepsToFixed :
    ∃ ψ : TopCat.toSSet.obj (TopCat.of (stepHoms n x)) ⟶
        (chainsAt (LittleCubesOperad n) (verts n x) : SSet.{0}),
      Canon.IsWeakEquivalence ψ ∧ ∀ r : Fin k, homSpaceCylinder (ψ ≫ chainArrow (verts n x) r) =
        (Δ[1] : SSet.{0}) ◁ stepProj n x r ≫
          coneSlice.homCylinder (C := CubeFam n) (verts n x r.castSucc) (verts n x r.succ) := by
  have hK : ∀ a b : CubeFam n, KanComplex (SimplicialCategory.sHom a b) := fun _ _ => inferInstance
  have hφ : ∀ r : Fin k, ∃ φ : coneSlice.homSpace (C := CubeFam n) (verts n x r.castSucc)
      (verts n x r.succ) ⟶ SSet.homSpace (LittleCubesOperad n) (verts n x r.castSucc)
        (verts n x r.succ), Canon.IsWeakEquivalence φ ∧ homSpaceCylinder φ =
          coneSlice.homCylinder (C := CubeFam n) (verts n x r.castSucc) (verts n x r.succ) :=
    fun r => by
      have := @SSet.kanComplex_uliftFunctor.{0} _
        (hK (x.obj r.castSucc).card (x.obj r.succ).card)
      have : KanComplex (coneSlice.homSpace (C := CubeFam n) (verts n x r.castSucc)
          (verts n x r.succ)) := this
      exact coneSlice.exists_isWeakEquivalence_homSpace (C := CubeFam n) _ _ hK
  choose φ hφ hcyl using hφ
  have := isIso_pi_stepProj n x
  let Θ := Pi.lift (stepProj n x) ≫ Limits.Pi.map φ
  have hΘ : Canon.IsWeakEquivalence Θ :=
    (Canon.IsWeakEquivalence.of_isIso _).comp (Canon.isWeakEquivalence_piMap φ hφ)
  have hrlp := rlp_chainsToArrows (X := LittleCubesOperad n) (verts n x)
  have := hrlp (initial.to (TopCat.toSSet.obj (TopCat.of (stepHoms n x))))
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (initial.to (chainsAt (LittleCubesOperad n) (verts n x) : SSet.{0}))
      (initial.to _) (chainsToArrows (verts n x)) Θ := ⟨initial.hom_ext _ _⟩
  refine ⟨sq.lift, ((isWeakEquivalence_chainsToArrows (X := LittleCubesOperad n)
    (verts n x)).comp_iff_left).1 (sq.fac_right.symm ▸ hΘ), fun r => ?_⟩
  have e : sq.lift ≫ chainArrow (verts n x) r = stepProj n x r ≫ φ r := by
    calc sq.lift ≫ chainArrow (verts n x) r
        = (sq.lift ≫ chainsToArrows (verts n x)) ≫ Pi.π _ r := by
          rw [Category.assoc]
          exact congrArg (sq.lift ≫ ·) (Pi.lift_π (chainArrow (verts n x)) r).symm
      _ = Θ ≫ Pi.π _ r := by rw [sq.fac_right]
      _ = stepProj n x r ≫ φ r := by simp [Θ]
  rw [e, homSpaceCylinder_comp, hcyl]
  rfl

/-- Over a vertex of the maps with fixed vertices lies the chain of its label. -/
theorem uncurry_comp_proj {v : Fin (k + 1) → (LittleCubesOperad n) _⦋0⦌}
    (σ : (chainsAt (LittleCubesOperad n) v : SSet.{0}) _⦋0⦌) :
    uncurry (SSet.yonedaEquiv.symm σ.1) ≫ LittleCubesOperad.proj n =
      fst (Δ[k] : SSet.{0}) Δ[0] ≫ shape ((fixedLabel v).app (op ⦋0⦌) σ) := by
  rw [← uncurry_natural_right]
  refine (congrArg uncurry (yonedaEquiv_symm_comp σ.1 _)).trans
    ((congrArg (fun z => uncurry (SSet.yonedaEquiv.symm z)) (toCore_fixedShape σ).symm).trans
      ((InfinityCat.NerveChains.toCore_app _).trans ?_))
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨t, e⟩ => ?_
  obtain ⟨g, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective e
  have hg : ∀ i, g.toOrderHom i = (0 : Fin 1) := fun _ => Subsingleton.elim (α := Fin 1) _ _
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i j f => ?_
  · show ((fixedShape v σ).obj (g.toOrderHom i)).of.obj _ = _
    rw [hg]
    rfl
  · have key : ∀ {p q : Fin 1} (u : p ⟶ q) (a b : Fin (k + 1)) (w : a ⟶ b),
        ((fixedShape v σ).obj p).of.map w ≫ ((fixedShape v σ).map u).iso.hom.app b ≍
          ((fixedShape v σ).obj 0).of.map w := fun {p q} u a b w => by
      obtain rfl : p = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : q = 0 := Subsingleton.elim (α := Fin 1) _ _
      have hu : ((fixedShape v σ).map u).iso.hom.app b = 𝟙 _ :=
        congrArg (fun η => η.iso.hom.app b)
          ((congrArg (fixedShape v σ).map (Subsingleton.elim u (𝟙 _))).trans
            ((fixedShape v σ).map_id 0))
      exact heq_of_eq ((congrArg (_ ≫ ·) hu).trans (Category.comp_id _))
    rw [CategoryTheory.conj_eqToHom_iff_heq']
    exact key _ _ _ _

/-- **The chain under a family of morphisms.** A map with fixed vertices whose arrows are given by
morphisms is labelled by `x` exactly when these lie over the maps of `x`. -/
theorem label_eq_iff_of_steps
    {ψ : TopCat.toSSet.obj (TopCat.of (stepHoms n x)) ⟶
      (chainsAt (LittleCubesOperad n) (verts n x) : SSet.{0})}
    (hψ : ∀ r : Fin k, homSpaceCylinder (ψ ≫ chainArrow (verts n x) r) =
      (Δ[1] : SSet.{0}) ◁ stepProj n x r ≫
        coneSlice.homCylinder (C := CubeFam n) (verts n x r.castSucc) (verts n x r.succ))
    (h : (TopCat.toSSet.obj (TopCat.of (stepHoms n x))) _⦋0⦌) :
    ((fixedLabel (verts n x)).app (op ⦋0⦌) (ψ.app _ h) : ComposableArrows FinPtd.{0} k) = x ↔
      ∀ r : Fin k, CubeFam.Hom.index (TopCat.toSSetObj₀Equiv h r) =
        chainMap x (Fin.castSucc_le_succ r) := by
  let σ := ψ.app (op ⦋0⦌) h
  let y : ComposableArrows FinPtd.{0} k := (fixedLabel (verts n x)).app (op ⦋0⦌) σ
  have hσ := uncurry_comp_proj σ
  have hobj : ∀ r, y.obj r = x.obj r := fun r => by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌))
      ((SSet.stdSimplex.obj₀Equiv.symm r, SSet.stdSimplex.objEquiv.symm (𝟙 _)) :
        (Δ[k] : SSet.{0}) _⦋0⦌ × (Δ[0] : SSet.{0}) _⦋0⦌)
    have hv : (uncurry (SSet.yonedaEquiv.symm σ.1)).app (op ⦋0⦌)
        ((SSet.stdSimplex.obj₀Equiv.symm r, SSet.stdSimplex.objEquiv.symm (𝟙 _)) :
          (Δ[k] : SSet.{0}) _⦋0⦌ × (Δ[0] : SSet.{0}) _⦋0⦌) = verts n x r := by
      refine (congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ LittleCubesOperad n =>
        φ.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _)))
          (atVertex_uncurry (SSet.yonedaEquiv.symm σ.1) r)).trans ?_
      refine Eq.trans (congrArg ((Canon.evalVertex _ _).app _) ?_) ((σ.2 r).trans ?_)
      · exact (((ihom (Δ[k] : SSet.{0})).obj (LittleCubesOperad n)).map_id_apply _ σ.1)
      · exact ((congrArg (fun g => (LittleCubesOperad n).map g (verts n x r))
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
            ((LittleCubesOperad n).map_id_apply _ _))
    exact (congrArg (fun F : ComposableArrows FinPtd.{0} 0 => F.obj 0)
      ((congrArg ((LittleCubesOperad.proj n).app (op ⦋0⦌)) hv).symm.trans e)).symm
  have hedge : ∀ r : Fin k,
      (ComposableArrows.mk₁ ((CubeFam.indexFunctor n).map
        (TopCat.toSSetObj₀Equiv h r : @Quiver.Hom (CubeFam n) _ _ _)) :
          ComposableArrows FinPtd.{0} 1) =
        (SimplexCategory.mkOfSucc r).toOrderHom.monotone.functor ⋙ y := fun r => by
    let t : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
    let h₁ := (TopCat.toSSet.obj (TopCat.of (stepHoms n x))).map
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op h
    have e := hψ r
    rw [homSpaceCylinder_comp, chainArrow_spec] at e
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋1⦌))
      ((t, h₁) : (Δ[1] : SSet.{0}) _⦋1⦌ × _)
    have eR : (coneSlice.homCylinder (C := CubeFam n) (verts n x r.castSucc)
        (verts n x r.succ)).app (op ⦋1⦌) (t, (stepProj n x r).app (op ⦋1⦌) h₁) =
          LittleCubesOperad.edge (TopCat.toSSetObj₀Equiv h r) :=
      LittleCubesOperad.homCylinder_edge ((stepProj n x r).app (op ⦋0⦌) h)
    have eL : (uncurry (SSet.yonedaEquiv.symm σ.1)).app (op ⦋1⦌)
        (((spineEdge r).app (op ⦋1⦌) t, SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) :
            (Δ[k] : SSet.{0}) _⦋1⦌ × (Δ[0] : SSet.{0}) _⦋1⦌) =
          LittleCubesOperad.edge (TopCat.toSSetObj₀Equiv h r) := by
      refine Eq.trans ?_ (e'.trans eR)
      have hu : uncurry (SSet.yonedaEquiv.symm σ.1) = (Δ[k] : SSet.{0}) ◁
          SSet.yonedaEquiv.symm σ ≫ uncurry (chainsAt (LittleCubesOperad n) (verts n x)).ι := by
        rw [← uncurry_natural_left, yonedaEquiv_symm_comp]
        rfl
      rw [hu]
      refine congrArg ((uncurry (chainsAt (LittleCubesOperad n) (verts n x)).ι).app (op ⦋1⦌))
        (Prod.ext rfl ?_)
      exact (NatTrans.naturality_apply ψ (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op h).symm
    have e'' := (congrArg ((LittleCubesOperad.proj n).app (op ⦋1⦌)) eL).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌)) _)
    exact (LittleCubesOperad.proj_app_edge _).symm.trans e''
  refine ⟨fun hy r => ?_, fun hr => ?_⟩
  · have hy' : y = x := hy
    have e := CategoryTheory.Functor.congr_hom (hy' ▸ hedge r)
      (homOfLE (Fin.zero_le (1 : Fin 2)))
    exact eq_of_heq ((CategoryTheory.conj_eqToHom_iff_heq' _ _ _ _).1 e)
  · refine ComposableArrows.ext hobj fun i hi => ?_
    have e := CategoryTheory.Functor.congr_hom (hedge ⟨i, hi⟩)
      (homOfLE (Fin.zero_le (1 : Fin 2)))
    rw [CategoryTheory.conj_eqToHom_iff_heq']
    refine HEq.trans ?_ (heq_of_eq (hr ⟨i, hi⟩))
    rw [CategoryTheory.conj_eqToHom_iff_heq'] at e
    exact e.symm

end FactorizationHomology.ChainLevels

end
