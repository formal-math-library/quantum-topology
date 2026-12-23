import Canon.CobordismProgram.BaseChange.Proofs.PartInvariance
import Canon.CobordismProgram.Collapse.Proofs.ColouredSpectrum
import Canon.CobordismProgram.Collapse.Proofs.PointBase
import Canon.CobordismProgram.Excision.Proofs.ThomFamily
import Canon.CobordismProgram.Excision.Proofs.Transfer
import Canon.CobordismProgram.InfiniteLoop.Proofs.StableInvariance

/-!
# Moving generators of the parts of the Madsen–Tillmann spectrum along maps of bases

A map of bases which is a weak homotopy equivalence onto a subset induces a local map of the
families of parts, so it carries vertices that generate up to group-local maps to ones that do,
and back.  Continuous loops of vectors in the complements give vertices and edges of the family.

## Main definitions

* `CobordismProgram.MadsenTillmann.baseMap θ f h`: the map of the families of parts of a map of
  bases.
* `CobordismProgram.MadsenTillmann.loopSimplex θ g hb hT`: the simplex of a family of loops of
  vectors in the complements.

## Main results

* `CobordismProgram.MadsenTillmann.isLocal_baseMap`
* `CobordismProgram.MadsenTillmann.isGroupLocal_elementMap_iff_baseMap`
-/

open CategoryTheory Simplicial Opposite Set Topology CobordismLow CobordismProgram.Excision
  CobordismProgram.StableGluing
open CobordismLow.Slices (elementMap)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.MadsenTillmann

variable {d : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  (θ : C(X, TopCat.infiniteGrassmannian d))

/-- The map of parts followed by the inclusion is the inclusion followed by the map of spectra. -/
theorem partMap_comp_restrictInclusion (f : C(Y, X)) (j : ℕ) {S : Set Y} {T : Set X}
    (h : MapsTo f S T) :
    partMap θ f j h ≫ restrictInclusion (Y := spectrumShift (madsenTillmann θ) j)
        (R := fun k ↦ part θ T (j + k)) =
      restrictInclusion (Y := spectrumShift (madsenTillmann (θ.comp f)) j)
        (R := fun k ↦ part (θ.comp f) S (j + k)) ≫ pullbackMap θ j f :=
  SequentialSpectrum.hom_ext fun _ _ ↦ rfl

/-- The maps of diagrams of the two composites agree. -/
theorem gammaDiagramMap_partMap_comp (f : C(Y, X)) {S : Set Y} {T : Set X} (h : MapsTo f S T) :
    gammaDiagramMap (partMap θ f d h) ≫
        gammaDiagramMap (restrictInclusion (Y := spectrumShift (madsenTillmann θ) d)
          (R := fun k ↦ part θ T (d + k))) =
      gammaDiagramMap (restrictInclusion (Y := spectrumShift (madsenTillmann (θ.comp f)) d)
          (R := fun k ↦ part (θ.comp f) S (d + k))) ≫ gammaDiagramMap (pullbackMap θ d f) :=
  congrArg (Functor.whiskerLeft _) ((infiniteLoopGammaMap_comp _ _).symm.trans
    ((congrArg infiniteLoopGammaMap (partMap_comp_restrictInclusion θ f d h)).trans
      (infiniteLoopGammaMap_comp _ _)))

/-- A map of bases carries the family over a subset to that over one containing its image. -/
theorem mapsInto_gammaDiagramMap_pullbackMap (f : C(Y, X)) {S : Set Y} {T : Set X}
    (h : MapsTo f S T) :
    Local.Sub.MapsInto (gammaDiagramMap (pullbackMap θ d f)) (thomFamily (θ.comp f) d S)
      (thomFamily θ d T) := by
  rintro i l _ ⟨u, rfl⟩
  exact ⟨((gammaDiagramMap (partMap θ f d h)).app i).app l u,
    ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
      (gammaDiagramMap_partMap_comp θ f h) i) l) u⟩

/-- The map of the families of parts of a map of bases. -/
def baseMap (f : C(Y, X)) {S : Set Y} {T : Set X} (h : MapsTo f S T) :
    (thomFamily (θ.comp f) d S).toDiagram ⟶ (thomFamily θ d T).toDiagram :=
  Local.Sub.restrictMap _ _ _ (mapsInto_gammaDiagramMap_pullbackMap θ f h)

/-- It is local when the map of bases is a weak homotopy equivalence onto the subset. -/
theorem isLocal_baseMap (f : C(Y, X)) {S : Set Y} {T : Set X} (hS : ∀ y, y ∈ S)
    (h : MapsTo f S T)
    (hf : (⟨fun y ↦ ⟨f y, h (hS y)⟩, f.continuous.subtype_mk _⟩ :
      C(Y, T)).IsWeakHomotopyEquiv) :
    Local.IsLocal (baseMap θ f h) := by
  have hw : Local.IsLocal (gammaDiagramMap (partMap θ f d h)) :=
    Local.isLocal_of_levelwise fun e ↦ isWeakEquivalence_infiniteLoopGammaMap _
      (weakEquivalences_partMap θ d f hS h hf) e.1
  refine Local.IsLocal.of_comp_left
    (Local.isLocal_of_isIso (thomFamilyIso (θ.comp f) d S).hom) ?_
  refine (congrArg Local.IsLocal ?_).mp
    (hw.comp (Local.isLocal_of_isIso (thomFamilyIso θ d T).hom))
  ext i l u
  refine Subtype.ext ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (gammaDiagramMap_partMap_comp θ f h) i) l) u

open Simplicial in
/-- **Generators move along a local map of bases**, forwards and backwards. -/
theorem isGroupLocal_elementMap_iff_baseMap (f : C(Y, X)) {S : Set Y} {T : Set X}
    (hS : ∀ y, y ∈ S) (h : MapsTo f S T)
    (hf : (⟨fun y ↦ ⟨f y, h (hS y)⟩, f.continuous.subtype_mk _⟩ :
      C(Y, T)).IsWeakHomotopyEquiv)
    {i : Local.Index 0} (u : ((thomFamily (θ.comp f) d S).toDiagram.obj i) _⦋0⦌) :
    IsGroupLocal (elementMap (((baseMap θ f h).app i).app (op ⦋0⦌) u)) ↔
      IsGroupLocal (elementMap u) := by
  have hl := isGroupLocal_of_isLocal (isLocal_baseMap θ f hS h hf)
  rw [← CobordismGeneral.Slices.elementMap_comp]
  exact ⟨fun hu ↦ IsGroupLocal.of_comp_right hl hu, fun hu ↦ hu.comp hl⟩

/-! ### Loops of vectors -/

variable {T : Set X} {q : ℕ} {l : SimplexCategoryᵒᵖ}
  (g : C(stdSimplex ℝ (Fin (l.unop.len + 1)) × (Fin q → I), Disc θ (d + q)))
  (hb : ∀ s, ∀ y ∈ Cube.boundary (Fin q), ‖(g (s, y)).1.2‖ = 1)

/-- The family of loops of a family of vectors, at a point of the simplex. -/
def vectorLoop (s : stdSimplex ℝ (Fin (l.unop.len + 1))) :
    GenLoop (Fin q) (Collapse.WedgeSpace θ 1 q)
      (((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj (1 : ℕ)).base q) :=
  ⟨⟨fun y ↦ Quot.mk _ (ThomSpace.mk θ (g (s, y)), 1),
    continuous_quot_mk.comp (((show Continuous (ThomSpace.mk θ (n := d + q)) from
      continuous_quot_mk.comp continuous_inl).comp
        (g.continuous.comp (Continuous.prodMk_right s))).prodMk continuous_const)⟩,
    fun y hy ↦ Quot.sound ⟨.inl (ThomSpace.mk_eq_base θ (hb s y hy)), .inl rfl⟩⟩

/-- The family of loops is continuous. -/
theorem continuous_vectorLoop : Continuous (vectorLoop θ g hb) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  exact continuous_quot_mk.comp (((show Continuous (ThomSpace.mk θ (n := d + q)) from
    continuous_quot_mk.comp continuous_inl).comp g.continuous).prodMk continuous_const)

/-- The simplex of a family of loops of vectors over a subset. -/
def loopSimplex (hT : ∀ p, (g p).1.1 ∈ T) :
    ((thomFamily θ d T).toDiagram.obj (objectIndex 0)).obj l :=
  ⟨(Limits.colimit.ι (loopSystem ((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj
      (1 : ℕ))) q).app l (((loopStage _ q).toSSetObjEquiv l).symm
        ⟨vectorLoop θ g hb, continuous_vectorLoop θ g hb⟩),
    (mem_gammaPart_iff _).2 ⟨q, _, rfl, fun t v ↦ (congrArg
      (fun G : C(stdSimplex ℝ (Fin (l.unop.len + 1)), loopStage _ q) ↦ (G t : GenLoop _ _ _) v ∈ _)
      (Equiv.apply_symm_apply _ _)).mpr
        ((mk_mem_range_smashRestrict _ _).2 (.inl (Or.inl (hT (t, v)))))⟩⟩

variable {θ} in
/-- Families with the same points give the same simplex. -/
theorem loopSimplex_congr
    {g' : C(stdSimplex ℝ (Fin (l.unop.len + 1)) × (Fin q → I), Disc θ (d + q))}
    (h : ∀ p, g' p = g p)
    (hb' : ∀ s, ∀ y ∈ Cube.boundary (Fin q), ‖(g' (s, y)).1.2‖ = 1)
    (hT : ∀ p, (g p).1.1 ∈ T) (hT' : ∀ p, (g' p).1.1 ∈ T) :
    loopSimplex θ g' hb' hT' = loopSimplex θ g hb hT := by
  obtain rfl : g' = g := ContinuousMap.ext h
  rfl

/-- The simplicial operators act on the parameters. -/
theorem map_loopSimplex {l' : SimplexCategoryᵒᵖ} (φ : l ⟶ l')
    (g' : C(stdSimplex ℝ (Fin (l'.unop.len + 1)) × (Fin q → I), Disc θ (d + q)))
    (h : ∀ s y, g' (s, y) = g (stdSimplex.map φ.unop.toOrderHom s, y))
    (hb' : ∀ s, ∀ y ∈ Cube.boundary (Fin q), ‖(g' (s, y)).1.2‖ = 1)
    (hT : ∀ p, (g p).1.1 ∈ T) (hT' : ∀ p, (g' p).1.1 ∈ T) :
    ((thomFamily θ d T).toDiagram.obj (objectIndex 0)).map φ (loopSimplex θ g hb hT) =
      loopSimplex θ g' hb' hT' := by
  refine Subtype.ext ((NatTrans.naturality_apply (Limits.colimit.ι (loopSystem
    ((smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj (1 : ℕ))) q) φ _).symm.trans
      (congrArg _ (((loopStage _ q).toSSetObjEquiv l').injective
        (ContinuousMap.ext fun s ↦ GenLoop.ext _ _ fun y ↦ ?_))))
  exact congrArg (fun z ↦ Quot.mk _ (ThomSpace.mk θ z, 1)) (h s y).symm

/-- A map of bases carries the simplex of a family to that of its image. -/
theorem baseMap_loopSimplex (f : C(Y, X)) {S : Set Y} (hf : MapsTo f S T)
    (g : C(stdSimplex ℝ (Fin (l.unop.len + 1)) × (Fin q → I), Disc (θ.comp f) (d + q)))
    (g' : C(stdSimplex ℝ (Fin (l.unop.len + 1)) × (Fin q → I), Disc θ (d + q)))
    (h : ∀ p, g' p = discMap θ f (d + q) (g p))
    (hb : ∀ s, ∀ y ∈ Cube.boundary (Fin q), ‖(g (s, y)).1.2‖ = 1)
    (hb' : ∀ s, ∀ y ∈ Cube.boundary (Fin q), ‖(g' (s, y)).1.2‖ = 1)
    (hS : ∀ p, (g p).1.1 ∈ S) (hT : ∀ p, (g' p).1.1 ∈ T) :
    ((baseMap θ f hf).app (objectIndex 0)).app l (loopSimplex (θ.comp f) g hb hS) =
      loopSimplex θ g' hb' hT := by
  refine Subtype.ext ((infiniteLoop_map_ι _ _).trans
    (congrArg _ (((loopStage _ q).toSSetObjEquiv l).injective
      (ContinuousMap.ext fun s ↦ GenLoop.ext _ _ fun y ↦ ?_))))
  exact congrArg (fun z ↦ Quot.mk _ (ThomSpace.mk θ z, 1)) (h (s, y)).symm

/-- Raising a family gives the same simplex. -/
theorem loopSimplex_raise
    (g' : C(stdSimplex ℝ (Fin (l.unop.len + 1)) × (Fin (q + 1) → I), Disc θ (d + (q + 1))))
    (h : ∀ s y, g' (s, y) = raise θ (y 0) (g (s, fun i ↦ y i.succ)))
    (hb' : ∀ s, ∀ y ∈ Cube.boundary (Fin (q + 1)), ‖(g' (s, y)).1.2‖ = 1)
    (hT : ∀ p, (g p).1.1 ∈ T) (hT' : ∀ p, (g' p).1.1 ∈ T) :
    loopSimplex θ g' hb' hT' = loopSimplex θ g hb hT := by
  let E := (smashFiniteSet (spectrumShift (madsenTillmann θ) d)).obj (1 : ℕ)
  let x := ((loopStage E q).toSSetObjEquiv l).symm
    ⟨vectorLoop θ g hb, continuous_vectorLoop θ g hb⟩
  have hw := ConcreteCategory.congr_hom (NatTrans.congr_app
    (Limits.colimit.w (loopSystem E) (homOfLE q.le_succ)) l) x
  refine Subtype.ext (Eq.trans (congrArg ((Limits.colimit.ι (loopSystem E) (q + 1)).app l) ?_) hw)
  rw [show (loopSystem E).map (homOfLE q.le_succ) = TopCat.toSSet.map (loopStageSucc E q) from
    Functor.ofSequence_map_homOfLE_succ _ q]
  refine ((loopStage E (q + 1)).toSSetObjEquiv l).injective
    (ContinuousMap.ext fun s ↦ GenLoop.ext _ _ fun y ↦ ?_)
  exact congrArg (fun z ↦ Quot.mk _ (ThomSpace.mk θ z, 1)) (h s y)

end CobordismProgram.MadsenTillmann
