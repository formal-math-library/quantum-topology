import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.OfInjective
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.SquareHom
import Canon.Lemmas.InfinityCat.PullbackFibreHo
import Mathlib.Algebra.Module.Shrink

/-!
# The maps between two sections as an injective system

Two coCartesian sections `x` and `F` of `q` along a diagram `j` on `D` give at each object of `D`
the maps from `x` to `F` in the homotopy category of the fibre, and along each arrow the map that
completes the squares.  With rings acting on the values of `x`, compatibly along the arrows of the
injections of nonempty finite sets, and transport additive, these form an injective system as soon
as the squares at the vertices are base changes.

## Main definitions and results

* `InfinityCat.nerveSectionVertex`, `InfinityCat.nerveSectionArrow`: the values of a section.
* `DerivedGeometry.SupportConditions.sectionHom`: the semilinear map along an arrow.
* `DerivedGeometry.SupportConditions.sectionHomSystem`: the injective system.
-/

universe u

open CategoryTheory Simplicial Opposite SSet Limits
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

namespace InfinityCat

variable {D : Type (u + 1)} [Category.{u + 1} D] {Z B : SSet.{u + 1}} {q : Z ⟶ B}
  {j : nerve D ⟶ B} (σ : nerve D ⟶ Z) (hσ : σ ≫ q = j)

include hσ in
/-- A section takes simplices to simplices over the diagram. -/
theorem app_section {n : SimplexCategoryᵒᵖ} (x : (nerve D).obj n) :
    q.app n (σ.app n x) = j.app n x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hσ n) x

/-- The value of a section at an object, in the fibre. -/
noncomputable def nerveSectionVertex (d : D) :
    (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨σ.app _ (nerveEquiv.symm d), (vertex_mem_fibre_iff q _ _).2 (app_section σ hσ _)⟩

/-- The value of a section at an object, in the homotopy category of the fibre. -/
noncomputable abbrev nerveSectionObj (d : D) : ((truncation 2).obj
    (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory :=
  HomotopyCategory.mk (V := (truncation 2).obj
    (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})) (nerveSectionVertex σ hσ d)

/-- The arrow of a section along an arrow of the category. -/
noncomputable def nerveSectionArrow {d d' : D} (l : d ⟶ d') :
    (mapHo (fibreTo q j d)).obj (nerveSectionObj σ hσ d) ⟶
      (mapHo (fibreTo q j d')).obj (nerveSectionObj σ hσ d') :=
  edgeArrow ((nerve.edgeMk l).map σ) (app_section σ hσ _)

/-- The arrow lies over the arrow of the category. -/
theorem isHomLift_nerveSectionArrow {d d' : D} (l : d ⟶ d') :
    (indexFunctor (pullback.snd q j)).IsHomLift l (nerveSectionArrow σ hσ l) :=
  isHomLift_edgeArrow _ _

variable [InnerFibration q]

/-- The arrows of a section with coCartesian edges are strongly cocartesian. -/
theorem isStronglyCocartesian_nerveSectionArrow {d d' : D} (l : d ⟶ d')
    (hl : IsCoCartesianEdge q (σ.app _ (nerve.edgeMk l).edge)) :
    (indexFunctor (pullback.snd q j)).IsStronglyCocartesian l (nerveSectionArrow σ hσ l) :=
  isStronglyCocartesian_edgeArrow _ _ hl

omit [InnerFibration q] in
/-- The arrows of a section compose. -/
theorem nerveSectionArrow_comp {d d' d'' : D} (l : d ⟶ d') (l' : d' ⟶ d'') :
    nerveSectionArrow σ hσ l ≫ nerveSectionArrow σ hσ l' = nerveSectionArrow σ hσ (l ≫ l') :=
  let t : Edge.CompStruct (nerve.edgeMk l) (nerve.edgeMk l') (nerve.edgeMk (l ≫ l')) :=
    Edge.CompStruct.mk (ComposableArrows.mk₂ l l') (nerve.δ₂_mk₂_eq l l')
      (nerve.δ₀_mk₂_eq l l') (nerve.δ₁_mk₂_eq l l')
  edgeArrow_comp _ _ _ _ _ _ rfl (t.map σ) (app_section σ hσ _)

end InfinityCat

namespace DerivedGeometry.SupportConditions

open InfinityCat
open FintypeCat (vertex point)

variable {D : Type (u + 1)} [Category.{u + 1} D] {Z B : SSet.{u + 1}} {q : Z ⟶ B}
  [InnerFibration q] {j : nerve D ⟶ B} {σx σF : nerve D ⟶ Z} (hσx : σx ≫ q = j)
  (hσF : σF ≫ q = j)
  (hxc : ∀ {d d' : D} (l : d ⟶ d'), IsCoCartesianEdge q (σx.app _ (nerve.edgeMk l).edge))
  [∀ d : D, Preadditive ((truncation 2).obj
    (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory]

/-- The maps of the values completing squares along an arrow. -/
noncomputable def sectionMap {d d' : D} (l : d ⟶ d')
    (g : nerveSectionObj σx hσx d ⟶
      nerveSectionObj σF hσF d) :
    nerveSectionObj σx hσx d' ⟶
      nerveSectionObj σF hσF d' :=
  haveI := isStronglyCocartesian_nerveSectionArrow σx hσx l (hxc l)
  haveI := isHomLift_nerveSectionArrow σF hσF l
  (isFibreModel_fibreTo q j d).squareMap (isFibreModel_fibreTo q j d')
    (nerveSectionArrow σx hσx l) (nerveSectionArrow σF hσF l) l g

variable {d d' : D} (l : d ⟶ d')
  (hT : ∃ T, IsAssociatedFunctor q ((nerve.edgeMk l).map j) T ∧ (mapHo T).Additive)

include hT in
/-- Additive transport makes the maps of the values additive. -/
theorem sectionMap_add
    (g g' : nerveSectionObj σx hσx d ⟶
      nerveSectionObj σF hσF d) :
    sectionMap hσx hσF hxc l (g + g') =
      sectionMap hσx hσF hxc l g + sectionMap hσx hσF hxc l g' := by
  obtain ⟨T, hT, _⟩ := hT
  obtain ⟨τ, hτc, hτ⟩ := exists_transportArrows l hT
  have := isStronglyCocartesian_nerveSectionArrow σx hσx l (hxc l)
  have := isHomLift_nerveSectionArrow σF hσF l
  exact (isFibreModel_fibreTo q j d).squareMap_add (isFibreModel_fibreTo q j d')
    (nerveSectionArrow σx hσx l) (nerveSectionArrow σF hσF l) l τ hτ g g'

variable {A₀ B₀ : Type*} [CommRing A₀] [CommRing B₀] (φ : A₀ →+* B₀)
  (α : A₀ →+* End (nerveSectionObj σx hσx d))
  (β : B₀ →+* End (nerveSectionObj σx hσx d'))
  (hαβ : ∀ r, (mapHo (fibreTo q j d)).map (α r) ≫ nerveSectionArrow σx hσx l =
    nerveSectionArrow σx hσx l ≫ (mapHo (fibreTo q j d')).map (β (φ r)))

/-- **The semilinear map of the maps of values along an arrow.** -/
noncomputable def sectionHom :
    letI := homModule α (nerveSectionObj σF hσF d)
    letI := homModule β (nerveSectionObj σF hσF d')
    (nerveSectionObj σx hσx d ⟶
        nerveSectionObj σF hσF d) →ₛₗ[φ]
      (nerveSectionObj σx hσx d' ⟶
        nerveSectionObj σF hσF d') :=
  haveI := isStronglyCocartesian_nerveSectionArrow σx hσx l (hxc l)
  haveI := isHomLift_nerveSectionArrow σF hσF l
  (isFibreModel_fibreTo q j d).squareHom (isFibreModel_fibreTo q j d')
    (nerveSectionArrow σx hσx l) (nerveSectionArrow σF hσF l) l φ α β hαβ
    (sectionMap_add hσx hσF hxc l hT)

omit [∀ d : D, Preadditive ((truncation 2).obj
  (fibre q (j.app _ (nerveEquiv.symm d)) : SSet.{u + 1})).HomotopyCategory] in
/-- The maps of values along composable arrows compose. -/
theorem sectionMap_comp {d'' : D} (l' : d' ⟶ d'')
    (g : nerveSectionObj σx hσx d ⟶
      nerveSectionObj σF hσF d) :
    sectionMap hσx hσF hxc (l ≫ l') g =
      sectionMap hσx hσF hxc l' (sectionMap hσx hσF hxc l g) := by
  have := isStronglyCocartesian_nerveSectionArrow σx hσx l (hxc l)
  have := isHomLift_nerveSectionArrow σF hσF l
  have := isStronglyCocartesian_nerveSectionArrow σx hσx l' (hxc l')
  have := isHomLift_nerveSectionArrow σF hσF l'
  have := isStronglyCocartesian_nerveSectionArrow σx hσx (l ≫ l') (hxc (l ≫ l'))
  have := isHomLift_nerveSectionArrow σF hσF (l ≫ l')
  exact (isFibreModel_fibreTo q j d).squareMap_squareMap (isFibreModel_fibreTo q j d')
    (nerveSectionArrow σx hσx l) (nerveSectionArrow σF hσF l) l (isFibreModel_fibreTo q j d'')
    (nerveSectionArrow σx hσx l') (nerveSectionArrow σF hσF l')
    (nerveSectionArrow σx hσx (l ≫ l')) (nerveSectionArrow σF hσF (l ≫ l'))
    (nerveSectionArrow_comp σx hσx l l') (nerveSectionArrow_comp σF hσF l l') g

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} {pt : ∀ (S : FintypeCat.{0}) [Nonempty S], D}
  {arr : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (φ : S ⟶ T),
    Function.Injective φ → (pt S ⟶ pt T)}
  (harr : ∀ {S T R : FintypeCat.{0}} [Nonempty S] [Nonempty T] [Nonempty R] (φ : S ⟶ T)
    (ψ : T ⟶ R) (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (h : Function.Injective (φ ≫ ψ)), arr (φ ≫ ψ) h = arr φ hφ ≫ arr ψ hψ)
  {act : ∀ (S : FintypeCat.{0}) [Nonempty S],
    U.obj S →+* End (nerveSectionObj σx hσx (pt S))}
  (hact : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (φ : S ⟶ T)
    (hφ : Function.Injective φ) (r : U.obj S),
    (mapHo (fibreTo q j (pt S))).map (act S r) ≫ nerveSectionArrow σx hσx (arr φ hφ) =
      nerveSectionArrow σx hσx (arr φ hφ) ≫
        (mapHo (fibreTo q j (pt T))).map (act T (U.map φ r)))
  (htr : ∀ {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (φ : S ⟶ T)
    (hφ : Function.Injective φ),
    ∃ G, IsAssociatedFunctor q ((nerve.edgeMk (arr φ hφ)).map j) G ∧ (mapHo G).Additive)
  [hsmall : ∀ (S : FintypeCat.{0}) [Nonempty S], Small.{u}
    (nerveSectionObj σx hσx (pt S) ⟶
      nerveSectionObj σF hσF (pt S))]
  (hbase : ∀ {S : FintypeCat.{0}} [Nonempty S] (s : S),
    letI := homModule (act FintypeCat.point) (nerveSectionObj σF hσF (pt FintypeCat.point))
    letI := homModule (act S) (nerveSectionObj σF hσF (pt S))
    (sectionHom hσx hσF hxc (arr (vertex s) (Function.injective_of_subsingleton _))
      (htr _ _) (U.map (vertex s)).hom (act FintypeCat.point) (act S)
      (hact _ _)).IsSemilinearBaseChange)

include harr hbase in
/-- **The maps between two sections as an injective system.** -/
noncomputable def sectionHomSystem : InjectiveSystem U :=
  letI (S : FintypeCat.{0}) [Nonempty S] := homModule (act S)
    (nerveSectionObj σF hσF (pt S))
  let e (S : FintypeCat.{0}) [Nonempty S] :=
    Shrink.linearEquiv.{u} (U.obj S) (nerveSectionObj σx hσx (pt S) ⟶
      nerveSectionObj σF hσF (pt S))
  let h {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (φ : S ⟶ T)
      (hφ : Function.Injective φ) :=
    sectionHom hσx hσF hxc (arr φ hφ) (htr φ hφ) (U.map φ).hom (act S) (act T) (hact φ hφ)
  { obj := fun S _ => ModuleCat.of (U.obj S)
      (Shrink.{u} (nerveSectionObj σx hσx (pt S) ⟶
        nerveSectionObj σF hσF (pt S)))
    map := fun {S T} _ _ φ hφ =>
      { toFun := fun z => (e T).symm (h φ hφ (e S z))
        map_add' := fun a b => by rw [map_add, map_add, map_add]
        map_smul' := fun r a => by rw [map_smul, map_smulₛₗ, map_smul] }
    map_comp := fun {S T R} _ _ _ φ ψ hφ hψ hφψ z => by
      refine congrArg (e R).symm ?_
      refine (congrArg (fun l => sectionMap hσx hσF hxc l (e S z))
        (harr φ ψ hφ hψ hφψ)).trans ((sectionMap_comp hσx hσF hxc _ _ _).trans ?_)
      exact congrArg (h ψ hψ) ((e T).apply_symm_apply _).symm
    isBaseChange := fun {S} _ s =>
      (hbase s).of_equiv _ (RingHom.id _) (RingHom.id _) (e FintypeCat.point).symm.toAddMonoidHom
        (e S).symm.toAddMonoidHom Function.surjective_id (e FintypeCat.point).symm.surjective
        (e S).symm.bijective (fun _ => rfl) (fun r m => map_smul (e FintypeCat.point).symm r m)
        (fun r m => map_smul (e S).symm r m) fun m =>
          congrArg (fun w => (e S).symm (h (vertex s) _ w))
            ((e FintypeCat.point).apply_symm_apply m).symm }

end DerivedGeometry.SupportConditions
