/-
Intervals times cubes as half open cubes.
-/
import Canon.ChainFactorization.CubeNerve
import Canon.Lemmas.ChainFactorization.CubeProductFunctor
import Canon.Lemmas.FieldTheoryResults.DefectTriple.FamilyProduct
import Canon.Lemmas.FieldTheoryResults.DefectTriple.ModuleIntervals

/-!
# Intervals times cubes

The product of a plain interval with a cube is a plain cube and that of a half open interval is a
half open one.  So the product of the envelope of left modules with the families of unions of
cubes maps to the operadic nerve of half open cubes, over the smash product.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.intervalCubes d`: the pairing.
* `FieldTheoryResults.DefectTriple.exists_moduleCubes`: the map of two variables.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open FactorizationHomology InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {d : ℕ}

/-- The product of two rectilinear maps depends continuously on both. -/
theorem continuous_consRect₂ :
    Continuous fun p : RectMap 1 × RectMap d => consRect p.1 p.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact Continuous.finCons ((continuous_apply 0).comp (RectMap.continuous_scale.comp continuous_fst))
      (RectMap.continuous_scale.comp continuous_snd)
  · exact Continuous.finCons ((continuous_apply 0).comp (RectMap.continuous_shift.comp continuous_fst))
      (RectMap.continuous_shift.comp continuous_snd)

variable {a a' a'' : HalfCubes 0} {b b' b'' : CubeObj d}

/-- The cubes of the product. -/
def pairObj (a : HalfCubes 0) (b : CubeObj d) : HalfCubes d :=
  ⟨a.card * b.down, fun z => a.marked (finProdFinEquiv.symm z).1⟩

/-- The target of a cube of the product. -/
def pairTarget (f : a ⟶ a') (g : b ⟶ b') (z : Fin (a.card * b.down)) : Fin (a'.card * b'.down) :=
  finProdFinEquiv (HalfCubes.target f (finProdFinEquiv.symm z).1,
    rectTarget g.1 (finProdFinEquiv.symm z).2)

/-- The coefficients of a cube of the product. -/
def pairPart (f : a ⟶ a') (g : b ⟶ b') (z : Fin (a.card * b.down)) : RectMap (d + 1) :=
  consRect (HalfCubes.part f (finProdFinEquiv.symm z).1)
    (rectPart g.1 g.2 (finProdFinEquiv.symm z).2)

/-- The images of two products coincide only where both pairs of factors coincide. -/
theorem eq_of_pairPart_eq {a₁ a₂ : HalfCubes 0} {b₁ b₂ : CubeObj d} (f₁ : a₁ ⟶ a')
    (f₂ : a₂ ⟶ a') (g₁ : b₁ ⟶ b') (g₂ : b₂ ⟶ b') {z₁ : Fin (a₁.card * b₁.down)}
    {z₂ : Fin (a₂.card * b₂.down)} {y₁ y₂ : Cube (d + 1)}
    (h : (pairTarget f₁ g₁ z₁, (pairPart f₁ g₁ z₁).apply y₁) =
      (pairTarget f₂ g₂ z₂, (pairPart f₂ g₂ z₂).apply y₂)) :
    f₁.1.map ((finProdFinEquiv.symm z₁).1, headPt y₁) =
        f₂.1.map ((finProdFinEquiv.symm z₂).1, headPt y₂) ∧
      g₁.1.map ((finProdFinEquiv.symm z₁).2, tailPt y₁) =
        g₂.1.map ((finProdFinEquiv.symm z₂).2, tailPt y₂) := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain ⟨ht, hr⟩ := Prod.mk.inj (finProdFinEquiv.injective h₁)
  have h₀' := congrArg headPt h₂
  have h₁' := congrArg tailPt h₂
  simp only [pairPart, headPt_consRect, tailPt_consRect] at h₀' h₁'
  rw [HalfCubes.map_points, HalfCubes.map_points, map_eq_rectPart _ g₁.2,
    map_eq_rectPart _ g₂.2]
  exact ⟨Prod.ext ht h₀', Prod.ext hr h₁'⟩

/-- The product of two embeddings is injective. -/
theorem injective_pair (f : a ⟶ a') (g : b ⟶ b') :
    Function.Injective (rectMap (pairTarget f g) (pairPart f g)) := by
  rintro ⟨z, y⟩ ⟨z', y'⟩ h
  obtain ⟨h₁, h₂⟩ := eq_of_pairPart_eq f f g g h
  obtain ⟨e₁, e₁'⟩ := Prod.mk.inj (f.1.injective_map h₁)
  obtain ⟨e₂, e₂'⟩ := Prod.mk.inj (g.1.injective_map h₂)
  exact Prod.ext (finProdFinEquiv.symm.injective (Prod.ext e₁ e₂))
    (eq_of_headPt_tailPt e₁' e₂')

/-- The product of two embeddings. -/
def pairMap (f : a ⟶ a') (g : b ⟶ b') : pairObj a b ⟶ pairObj a' b' :=
  HalfCubes.ofData _ _ (pairTarget f g) (pairPart f g) (injective_pair f g) fun z hz =>
    ⟨by
      exact (congrArg (fun q : Fin a'.card × Fin b'.down => a'.marked q.1)
        (finProdFinEquiv.symm_apply_apply _)).trans (HalfCubes.marked_target f hz),
    HalfCubes.part_end f hz⟩

/-- The target of the product. -/
theorem target_pairMap (f : a ⟶ a') (g : b ⟶ b') (z : Fin (a.card * b.down)) :
    HalfCubes.target (pairMap f g) z = pairTarget f g z :=
  HalfCubes.target_ofData (pairObj a b) (pairObj a' b') _ _ _ _ z

/-- The coefficients of the product. -/
theorem part_pairMap (f : a ⟶ a') (g : b ⟶ b') (z : Fin (a.card * b.down)) :
    HalfCubes.part (pairMap f g) z = pairPart f g z :=
  HalfCubes.part_ofData (pairObj a b) (pairObj a' b') _ _ _ _ z

/-- A point of a product in terms of the factors. -/
theorem map_pairMap (f : a ⟶ a') (g : b ⟶ b') (z : Fin (a.card * b.down)) (y : Cube (d + 1)) :
    (pairMap f g).1.map (z, y) = (pairTarget f g z, (pairPart f g z).apply y) := by
  exact (HalfCubes.map_points (pairMap f g) z y).trans
    (Prod.ext (target_pairMap f g z) (congrArg (fun ρ : RectMap (d + 1) => ρ.apply y)
      (part_pairMap f g z)))

variable (d) in
/-- **Intervals times cubes**, as a functor of two variables. -/
def intervalCubes :
    PairingData (HalfCubes.points 0) (CubeObj.points d) (HalfCubes.points d) where
  obj := pairObj
  map := pairMap
  map_id a b := HalfCubes.hom_ext
    (fun z => by
      refine (target_pairMap _ _ z).trans ?_
      exact (finProdFinEquiv.apply_symm_apply z).trans rfl)
    fun z => by
      refine (part_pairMap _ _ z).trans (Eq.trans ?_ (HalfCubes.part_id _ z).symm)
      exact (congrArg₂ consRect (HalfCubes.part_id a _) (rectPart_id _ _)).trans consRect_one
  map_comp f f' g g' := HalfCubes.hom_ext
    (fun z => by
      refine (target_pairMap _ _ z).trans (Eq.trans ?_ (HalfCubes.target_comp _ _ z).symm)
      refine Eq.trans ?_ (target_pairMap f' g' _).symm
      refine Eq.trans ?_ (congrArg (pairTarget f' g') (target_pairMap f g z)).symm
      simp only [pairTarget, Equiv.symm_apply_apply, HalfCubes.target_comp]
      exact congrArg (fun t => finProdFinEquiv (_, t)) (rectTarget_comp g.1 g'.1 g.2 g'.2 _))
    fun z => by
      refine (part_pairMap _ _ z).trans (Eq.trans ?_ (HalfCubes.part_comp _ _ z).symm)
      refine Eq.trans ?_ (congrArg₂ RectMap.comp ((part_pairMap f' g' _).trans
        (congrArg (pairPart f' g') (target_pairMap f g z))) (part_pairMap f g z)).symm
      simp only [pairPart, pairTarget, Equiv.symm_apply_apply, HalfCubes.part_comp]
      exact (congrArg (consRect _) (rectPart_comp g.1 g'.1 g.2 g'.2 _ _)).trans
        (consRect_comp _ _ _ _)
  continuous_map a a' b b' := by
    refine continuous_iff_continuousAt.2 fun p₀ => ?_
    have hlc : IsLocallyConstant fun p : (a ⟶ a') × (b ⟶ b') => fun z => pairTarget p.1 p.2 z := by
      refine (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun z => ?_)
      exact (continuous_of_discreteTopology (f := finProdFinEquiv)).comp
        (((HalfCubes.continuous_target _).comp continuous_fst).prodMk
          (((continuous_rectTarget _).comp continuous_subtype_val).comp continuous_snd))
    refine ContinuousOn.continuousAt ?_ ((hlc.isOpen_fiber
      (fun z => pairTarget p₀.1 p₀.2 z)).mem_nhds rfl)
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (HalfCubes.continuous_ofData (pairObj a b) (pairObj a' b')
      (fun z => pairTarget p₀.1 p₀.2 z) (fun p z => pairPart p.1.1 p.1.2 z) (fun z => ?_)
      (fun p => ?_) fun p z hz => ?_) fun p => ?_
    · exact continuous_consRect₂.comp ((((HalfCubes.continuous_part _).comp continuous_fst).comp
        continuous_subtype_val).prodMk (((continuous_rectPart _).comp continuous_snd).comp
          continuous_subtype_val))
    · have hp : (fun z => pairTarget p₀.1 p₀.2 z) = fun z => pairTarget p.1.1 p.1.2 z := p.2.symm
      exact (congrArg (fun t => Function.Injective (rectMap t (pairPart p.1.1 p.1.2))) hp).mpr
        (injective_pair _ _)
    · have hp : pairTarget p.1.1 p.1.2 z = pairTarget p₀.1 p₀.2 z := congrFun p.2 z
      rw [← hp]
      refine ⟨?_, HalfCubes.part_end p.1.1 hz⟩
      exact (congrArg (fun q : Fin a'.card × Fin b'.down => a'.marked q.1)
        (finProdFinEquiv.symm_apply_apply _)).trans (HalfCubes.marked_target p.1.1 hz)
    · refine HalfCubes.hom_ext (fun z => ?_) fun z => ?_
      · exact (HalfCubes.target_ofData (pairObj a b) (pairObj a' b') _ _ _ _ z).trans
          ((congrFun p.2 z).symm.trans (target_pairMap _ _ z).symm)
      · exact (HalfCubes.part_ofData (pairObj a b) (pairObj a' b') _ _ _ _ z).trans
          (part_pairMap _ _ z).symm
  injective_map f g _ _ := (pairMap f g).1.injective_map
  disjoint_map f₁ f₂ g₁ g₂ h := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨z, y⟩, rfl⟩ ⟨⟨z', y'⟩, he⟩
    obtain ⟨e₁, e₂⟩ := eq_of_pairPart_eq f₂ f₁ g₂ g₁
      ((map_pairMap f₂ g₂ z' y').symm.trans (he.trans (map_pairMap f₁ g₁ z y)))
    rcases h with h | h
    · exact Set.disjoint_left.1 h ⟨_, rfl⟩ ⟨_, e₁⟩
    · exact Set.disjoint_left.1 h ⟨_, rfl⟩ ⟨_, e₂⟩

variable (d) in
/-- **Left modules times cubes as half open cubes**: a map of two variables over the smash
product of pointed finite sets, which comes from a map `Λ` on left modules lifting the classes of
operations. -/
theorem exists_moduleCubes :
    ∃ (Λ : nerve ModuleFamily.{1} ⟶
        OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0)))
      (M : nerve ModuleFamily.{1} ⊗ (cubeFamilies.{1} d : SSet.{1}) ⟶
        OperadicNerve (HalfCubes.points d) (HalfCubes.continuous_comp (d := d))),
      Λ ≫ HalfIntervals.toClasses = nerveMap HalfIntervals.intervalClasses ∧
        M = (Λ ⊗ₘ (cubesAsNerve d).hom) ≫ (intervalCubes d).nerveProd ∧
        M ≫ OperadicNerve.proj _ _ =
          smashProj moduleEnvelope.{1} (cubeFamilies.proj.{1} d) := by
  obtain ⟨Λ, h₁, h₂⟩ := HalfIntervals.exists_moduleIntervals
  refine ⟨Λ, _, h₁, rfl, ?_⟩
  rw [Category.assoc, PairingData.nerveProd_comp_proj, smashProj, smashProj, ← Category.assoc,
    MonoidalCategory.tensorHom_comp_tensorHom, h₂]
  rw [cubesAsNerve, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    Category.assoc, ← CubeObj.nerveIso_hom_comp_proj, Iso.inv_hom_id_assoc,
    ← RectFam.nerveIso_hom_comp_proj, Iso.inv_hom_id_assoc]

end FieldTheoryResults.DefectTriple
