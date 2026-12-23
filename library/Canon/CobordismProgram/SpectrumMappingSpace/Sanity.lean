import Canon.AlgebraicTopology.HomotopyColimit.Basic.Sanity
import Canon.CobordismProgram.SpectrumMappingSpace
import Canon.CobordismProgram.SpectrumStabilisation.Sanity
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Evaluation
import Canon.Lemmas.CobordismProgram.SpectrumMaps.HomotopyCategory
import Canon.Lemmas.CobordismProgram.SpectrumMaps.Invariance
import Canon.Lemmas.CobordismProgram.SpectrumMaps.OmegaTarget
import Canon.Lemmas.CobordismProgram.SpectrumMaps.TargetInvariance
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Indiscrete

/-!
# Tests of the space of maps between spectra of simplicial sets

* The vertices with homotopies constant in time are exactly the maps of spectra, different maps
  give different vertices, and postcomposition acts on these vertices by composition.
* Into a spectrum of points, and out of one, there is one simplex in every degree: only the
  zero map, so the maps are based.
* Homotopic maps of spectra give vertices in one path component.
* Out of the spectrum with two points in level `0`, into a spectrum with one interesting level
  `0`, the space of maps is that level, in every degree.
* Out of the same spectrum, into a spectrum whose level `1` is a simplicial set `edgeLabels`
  determined by its edges, there are exactly two vertices, one for each label that the inner
  diagonal of the square may carry: the level `1` enters through the homotopies, and one of the
  two vertices is no map of spectra.
* For two points and their classifying space, with the loop as structure map, the levels are
  tied: the identity in level `1` forbids the zero map in level `0`, and the identity and the
  zero map lie in different path components.
* Moving both spectra up by a level changes nothing, so in every level there are the two vertices.
* Into a spectrum with Kan levels the space of maps does not change along a level equivalence of
  sources, and out of the free spectrum at a level it is weakly equivalent to that level.
* Into an Ω-spectrum `LY` its components out of the free spectrum at the level `n` are the stable
  group `π_(-n) Y`, for `n = 0` the homotopy classes `[S, Y]` of the homotopy category.
* The targets of the mapping space are Ω-spectra: `LY` is one, two points in the level `0` below
  points are none.  Into them it is a Kan complex, level equivalences of either spectrum do not
  change it, its components out of every `E` into `LY` are `[|E|, Y]`, and it is no set: into two
  indiscrete points it has edges with different ends.
* It is the mapping space of (6.7): the homotopy classes of maps from `L` into it are the maps
  `|E ∧ L₊| → |F|` of the homotopy category, naturally in all three, and its components are
  `[|E|, |F|]`, the vertex of a map of spectra going to the class of that map.  Only the high
  levels of the source matter, so out of the two points in level `0` it is contractible.
-/

namespace CobordismProgram

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

universe u

namespace SpectrumMappingSpaceSanity

/-- A map into the final simplicial set is determined. -/
theorem hom_unit_eq {K : SSet.{u}} (f g : K ⟶ 𝟙_ SSet.{u}) : f = g :=
  (toUnit_unique f g)

/-- Different maps of spectra give different vertices. -/
theorem ofHom_injective (E F : SSet.Spectrum.{u}) :
    Function.Injective (coherentMapsSpace.ofHom : (E ⟶ F) → _) := by
  intro f g h
  refine SSet.Spectrum.Hom.ext (funext fun n => ?_)
  have h' := congrFun (congrArg CoherentSpectrumMap.app h) n
  have e : lift (𝟙 (E.X n)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : E.X n ⟶ Δ[0]) ≫
      fst _ _ = 𝟙 (E.X n) := lift_fst _ _
  calc f.app n =
      (lift (𝟙 (E.X n)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : E.X n ⟶ Δ[0]) ≫ fst _ _) ≫
        f.app n := by rw [e, Category.id_comp]
    _ = (lift (𝟙 (E.X n))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : E.X n ⟶ Δ[0]) ≫ fst _ _) ≫
        g.app n := by
          rw [Category.assoc, Category.assoc]
          exact congrArg (_ ≫ ·) h'
    _ = g.app n := by rw [e, Category.id_comp]

/-- Postcomposition acts on the vertices of maps of spectra by composition. -/
theorem map_ofHom {E F F' : SSet.Spectrum.{u}} (f : E ⟶ F) (g : F ⟶ F') :
    (coherentMapsSpace.map E g).app (op ⦋0⦌) (coherentMapsSpace.ofHom f) =
      coherentMapsSpace.ofHom (f ≫ g) :=
  CoherentSpectrumMap.ext (funext fun _ => Category.assoc _ _ _)
    (funext fun n => by
      change
        (fst _ _ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n ≫ f.app (n + 1)) ≫ g.app (n + 1) =
        fst _ _ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n ≫ f.app (n + 1) ≫ g.app (n + 1)
      simp only [Category.assoc])

/-- The base point is the zero map, which every map of targets keeps. -/
theorem map_zero {E F F' : SSet.Spectrum.{u}} (g : F ⟶ F') :
    (coherentMapsSpace.zero E F).app = (fun n => toUnit _ ≫ F.base n) ∧
      (coherentMapsSpace.map E g).app (op ⦋0⦌) (coherentMapsSpace.zero E F) =
        coherentMapsSpace.zero E F' :=
  ⟨rfl, CoherentSpectrumMap.ext
    (funext fun n => (Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·) (g.base n)))
    (funext fun n => (Category.assoc _ _ _).trans (congrArg (toUnit _ ≫ ·) (g.base (n + 1))))⟩

/-- The vertices with homotopies constant in time are the maps of spectra. -/
theorem exists_ofHom_eq_iff {E F : SSet.Spectrum.{u}} (g : (coherentMapsSpace E F) _⦋0⦌) :
    (∃ f, coherentMapsSpace.ofHom f = g) ↔
      ∀ n, g.homotopy n = fst _ _ ≫ SSet.ι₀ ≫ g.homotopy n := by
  constructor
  · rintro ⟨f, rfl⟩ n
    ext k p
    rfl
  · intro h
    let c : ∀ {X : SSet.{u}}, X ⟶ Δ[0] := fun {X} => SSet.stdSimplex.isTerminalObj₀.from X
    have hc : ∀ {k} (a b : (Δ[0] : SSet.{u}).obj k), a = b := fun a b =>
      SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
    have happ : ∀ n k (x : (E.X n).obj k) (z : (Δ[0] : SSet.{u}).obj k),
        (g.app n).app k (x, z) = (g.app n).app k (x, c.app k x) := fun n k x z =>
      congrArg (fun w => (g.app n).app k (x, w)) (hc _ _)
    have hstart : ∀ n k (p : (((E.X n ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u}).obj k),
        (g.homotopy n).app k p =
          (g.app (n + 1)).app k ((E.σ n).app k (p.1.1.1, p.1.2), p.1.1.2) := fun n k p =>
      (congrArg (fun w : ((E.X n ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X (n + 1) => w.app k p) (h n)).trans
        (congrArg (fun w : (E.X n ⊗ Δ[0]) ⊗ Δ[1] ⟶ F.X (n + 1) => w.app k p.1)
          (g.homotopy_zero n))
    let f : E ⟶ F :=
      SSet.Spectrum.Hom.mk (fun n => lift (𝟙 _) c ≫ g.app n)
        (fun n => by
          ext k p
          exact congrArg (fun w : 𝟙_ SSet.{u} ⊗ Δ[0] ⟶ F.X n =>
            w.app k (p, c.app k ((E.base n).app k p))) (g.app_base n))
        (fun n => by
          ext k ⟨x, e⟩
          exact (happ (n + 1) k _ (c.app k x)).symm.trans
            ((hstart n k (((x, c.app k x), e), SSet.stdSimplex.const 1 1 k)).symm.trans
              (congrArg
                (fun w : (E.X n ⊗ Δ[0]) ⊗ Δ[1] ⟶ F.X (n + 1) => w.app k ((x, c.app k x), e))
                (g.homotopy_one n))))
    refine ⟨f, CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun n => ?_)⟩
    · ext k ⟨x, z⟩
      exact (happ n k x z).symm
    · ext k ⟨⟨⟨x, z⟩, e⟩, t⟩
      exact (happ (n + 1) k _ z).symm.trans (hstart n k (((x, z), e), t)).symm

/-- A map to `Δ[1]` through a vertex of `Δ[1]` is constant at that vertex. -/
theorem map_δ_app (i : Fin 2) {l : SimplexCategoryᵒᵖ}
    (q : ((SSet.stdSimplex.obj ⦋0⦌ : SSet.{u})).obj l) :
    (SSet.stdSimplex.map (SimplexCategory.δ i)).app l q =
      (SSet.const (X := (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}))
        (SSet.stdSimplex.obj₀Equiv.symm i.rev : (Δ[1] : SSet.{u}) _⦋0⦌)).app l q := by
  obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective q
  apply SSet.stdSimplex.objEquiv.injective
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
  change (SimplexCategory.δ i).toOrderHom (θ.toOrderHom a) = i.rev
  have key : ∀ (i : Fin 2) (b : Fin 1), (SimplexCategory.δ i).toOrderHom b = i.rev := by decide
  exact key i _

/-- Homotopic maps of spectra give vertices in one path component. -/
theorem π₀_mk_ofHom_eq {E F : SSet.Spectrum.{u}} (f g : E ⟶ F) (H : ∀ n, E.X n ⊗ Δ[1] ⟶ F.X n)
    (h₀ : ∀ n, SSet.ι₀ ≫ H n = f.app n) (h₁ : ∀ n, SSet.ι₁ ≫ H n = g.app n)
    (hbase : ∀ n, (E.base n ▷ Δ[1]) ≫ H n = toUnit _ ≫ F.base n)
    (hσ : ∀ n, lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n) (fst _ _ ≫ snd _ _) ≫ H (n + 1) =
      (H n ▷ Δ[1]) ≫ F.σ n) :
    SSet.π₀.mk (coherentMapsSpace.ofHom f) = SSet.π₀.mk (coherentMapsSpace.ofHom g) := by
  let e : (coherentMapsSpace E F) _⦋1⦌ :=
    { app := H
      app_base := hbase
      homotopy := fun n =>
        fst _ _ ≫ lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n) (fst _ _ ≫ snd _ _) ≫ H (n + 1)
      homotopy_zero := fun n => by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp]
      homotopy_one := fun n => by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp, hσ n]
      homotopy_base := fun n => by
        ext l ⟨⟨⟨x, q⟩, a⟩, b⟩
        refine (congrArg (fun y => (H (n + 1)).app l (y, q))
          (congrArg (fun t : 𝟙_ SSet.{u} ⊗ Δ[1] ⟶ E.X (n + 1) => t.app l (x, a))
            (E.σ_base n))).trans ?_
        exact congrArg (fun t : 𝟙_ SSet.{u} ⊗ Δ[1] ⟶ F.X (n + 1) => t.app l (x, q)) (hbase (n + 1))
      homotopy_boundary := fun n => by
        ext l ⟨⟨⟨x, q⟩, a⟩, b⟩
        refine (congrArg (fun y => (H (n + 1)).app l (y, q))
          (congrArg (fun t : E.X n ⊗ ((∂Δ[1] : SSet.{u})) ⟶ E.X (n + 1) => t.app l (x, a))
            (E.σ_boundary n))).trans ?_
        exact congrArg (fun t : 𝟙_ SSet.{u} ⊗ Δ[1] ⟶ F.X (n + 1) => t.app l (PUnit.unit, q))
          (hbase (n + 1)) }
  have face : ∀ (i : Fin 2) (k : E ⟶ F),
      (∀ n, lift (𝟙 (E.X n)) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i.rev)) ≫ H n = k.app n) →
        (coherentMapsSpace E F).map (SimplexCategory.δ i).op e =
          coherentMapsSpace.ofHom k := by
    intro i k hk
    have key : ∀ (n : ℕ) {l : SimplexCategoryᵒᵖ} (x : (E.X n).obj l)
        (q : ((SSet.stdSimplex.obj ⦋0⦌ : SSet.{u})).obj l),
        (H n).app l (x, (SSet.stdSimplex.map (SimplexCategory.δ i)).app l q) =
          (k.app n).app l x := by
      intro n l x q
      rw [map_δ_app]
      exact congrArg (fun t => t.app l x) (hk n)
    refine CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun n => ?_)
    · ext l ⟨x, q⟩
      exact key n x q
    · ext l ⟨⟨⟨x, q⟩, a⟩, b⟩
      exact key (n + 1) ((E.σ n).app l (x, a)) q
  exact SSet.π₀.sound
    { edge := e
      src_eq := face 1 f h₀
      tgt_eq := face 0 g h₁ }

/-- The maps `H` are a homotopy of maps of spectra from `f` to `g`: they keep the base points and
are compatible with the structure maps. -/
structure IsSpectrumHomotopy {E F : SSet.Spectrum.{u}} (f g : E ⟶ F)
    (H : ∀ n, E.X n ⊗ Δ[1] ⟶ F.X n) : Prop where
  start n : SSet.ι₀ ≫ H n = f.app n
  finish n : SSet.ι₁ ≫ H n = g.app n
  base n : (E.base n ▷ Δ[1]) ≫ H n = toUnit _ ≫ F.base n
  structMap n : lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ E.σ n) (fst _ _ ≫ snd _ _) ≫ H (n + 1) =
    (H n ▷ Δ[1]) ≫ F.σ n

/-- In short: maps of spectra with a homotopy give vertices in one path component. -/
theorem IsSpectrumHomotopy.π₀_mk_ofHom_eq {E F : SSet.Spectrum.{u}} {f g : E ⟶ F}
    {H : ∀ n, E.X n ⊗ Δ[1] ⟶ F.X n} (h : IsSpectrumHomotopy f g H) :
    SSet.π₀.mk (coherentMapsSpace.ofHom f) = SSet.π₀.mk (coherentMapsSpace.ofHom g) :=
  SpectrumMappingSpaceSanity.π₀_mk_ofHom_eq f g H h.start h.finish h.base h.structMap

/-- The spectrum all of whose levels are a point. -/
def point : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (fun _ => 𝟙_ SSet.{u}) (fun _ => 𝟙 _) (fun _ => toUnit _)
    (fun _ => hom_unit_eq _ _) (fun _ => hom_unit_eq _ _)

/-- Into the spectrum of points there is exactly one simplex in every degree. -/
theorem nonempty_unique_simplices_point (E : SSet.Spectrum.{u}) (k : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((coherentMapsSpace E point).obj k)) :=
  ⟨{ default :=
      { app := fun _ => toUnit _
        app_base := fun _ => hom_unit_eq _ _
        homotopy := fun _ => toUnit _
        homotopy_zero := fun _ => hom_unit_eq _ _
        homotopy_one := fun _ => hom_unit_eq _ _
        homotopy_base := fun _ => hom_unit_eq _ _
        homotopy_boundary := fun _ => hom_unit_eq _ _ }
     uniq := fun _ => CoherentSpectrumMap.ext (funext fun _ => hom_unit_eq _ _)
      (funext fun _ => hom_unit_eq _ _) }⟩

/-- Out of the spectrum of points there is exactly one simplex in every degree: the zero map. -/
theorem nonempty_unique_simplices_from_point (F : SSet.Spectrum.{u}) (k : SimplexCategoryᵒᵖ) :
    Nonempty (Unique ((coherentMapsSpace point F).obj k)) :=
  ⟨{ default :=
      { app := fun n => toUnit _ ≫ F.base n
        app_base := fun n => by rw [← Category.assoc, comp_toUnit]
        homotopy := fun n => toUnit _ ≫ F.base (n + 1)
        homotopy_zero := fun n => by
          rw [← Category.assoc, comp_toUnit, ← Category.assoc, comp_toUnit]
        homotopy_one := fun n => by
          rw [← Category.assoc, comp_toUnit, comp_whiskerRight, Category.assoc, F.σ_base,
            ← Category.assoc, comp_toUnit]
        homotopy_base := fun n => by rw [← Category.assoc, comp_toUnit]
        homotopy_boundary := fun n => by rw [← Category.assoc, comp_toUnit] }
     uniq := fun g => by
      refine CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun n => ?_)
      · ext l p
        exact congrArg (fun t : 𝟙_ SSet.{u} ⊗ SSet.stdSimplex.obj k.unop ⟶ F.X n => t.app l p)
          (g.app_base n)
      · ext l p
        exact congrArg (fun t : ((𝟙_ SSet.{u} ⊗ SSet.stdSimplex.obj k.unop) ⊗ Δ[1]) ⊗ Δ[1] ⟶
          F.X (n + 1) => t.app l p) (g.homotopy_base n) }⟩

/-- The levels of a spectrum that is a point outside level `0`. -/
abbrev zeroLevels (K : SSet.{0}) (n : ℕ) : SSet.{0} :=
  match n with
  | 0 => K
  | _ + 1 => 𝟙_ SSet.{0}

/-- The spectrum with level `0` a pointed simplicial set and points above. -/
abbrev atLevelZero (K : SSet.{0}) (x : 𝟙_ SSet.{0} ⟶ K) : SSet.Spectrum.{0} :=
  SSet.Spectrum.mk (zeroLevels K)
    (fun n => match n with
      | 0 => x
      | _ + 1 => 𝟙 _)
    (fun _ => toUnit _) (fun _ => hom_unit_eq _ _) (fun _ => hom_unit_eq _ _)

/-- The constant simplicial set on two points. -/
abbrev twoPoints : SSet.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj Bool

/-- The base point `false` of the two points. -/
def twoPoints.base : 𝟙_ SSet.{0} ⟶ twoPoints where
  app _ := ↾fun _ => false
  naturality _ _ _ := rfl

/-- The spectrum with two points in level `0`, one of them the base point, and points above. -/
abbrev zeroSphere : SSet.Spectrum.{0} :=
  atLevelZero twoPoints twoPoints.base

/-- The map that carries the copy at `true` along a simplex and the other copy to the base. -/
def choose {K : SSet.{0}} (x : 𝟙_ SSet.{0} ⟶ K) {k : SimplexCategoryᵒᵖ} (a : K.obj k) :
    twoPoints ⊗ SSet.stdSimplex.obj k.unop ⟶ K where
  app l := ↾fun p => Bool.rec (x.app l PUnit.unit) ((SSet.yonedaEquiv.symm a).app l p.2) p.1
  naturality l l' θ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    obtain ⟨b, q⟩ := p
    cases b
    · exact NatTrans.naturality_apply x θ PUnit.unit
    · exact NatTrans.naturality_apply (SSet.yonedaEquiv.symm a) θ q

/-- The simplices of the space of maps from the two points in level `0` into a spectrum with one
level `0` are the simplices of that level. -/
theorem nonempty_simplices_atLevelZero (K : SSet.{0}) (x : 𝟙_ SSet.{0} ⟶ K)
    (k : SimplexCategoryᵒᵖ) :
    Nonempty ((coherentMapsSpace zeroSphere (atLevelZero K x)).obj k ≃ K.obj k) := by
  refine ⟨
    { toFun := fun f => (f.app 0).app k
        (show (twoPoints ⊗ SSet.stdSimplex.obj k.unop).obj k from
          ((true : Bool), SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)))
      invFun := fun a =>
        { app := fun n => match n with
            | 0 => choose x a
            | _ + 1 => toUnit _
          app_base := fun n => match n with
            | 0 => by ext l p; rfl
            | _ + 1 => hom_unit_eq _ _
          homotopy := fun _ => toUnit _
          homotopy_zero := fun _ => hom_unit_eq _ _
          homotopy_one := fun _ => hom_unit_eq _ _
          homotopy_base := fun _ => hom_unit_eq _ _
          homotopy_boundary := fun _ => hom_unit_eq _ _ }
      left_inv := fun f => ?_
      right_inv := fun a => ?_ }⟩
  · refine CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun _ => hom_unit_eq _ _)
    match n with
    | 0 =>
      ext l ⟨b, q⟩
      cases b
      · exact (congrArg (fun t : 𝟙_ SSet.{0} ⊗ SSet.stdSimplex.obj k.unop ⟶ K =>
          t.app l (PUnit.unit, q)) (f.app_base 0)).symm
      · obtain ⟨θ, rfl⟩ := SSet.stdSimplex.objEquiv.symm.surjective q
        refine (SSet.yonedaEquiv_symm_app_objEquiv_symm _ θ).trans ?_
        refine (NatTrans.naturality_apply (f.app 0) θ.op
          (show (twoPoints ⊗ SSet.stdSimplex.obj k.unop).obj k from
            ((true : Bool), SSet.stdSimplex.objEquiv.symm (𝟙 k.unop)))).symm.trans ?_
        exact congrArg (fun q => (f.app 0).app l ((true : Bool), q))
          (congrArg SSet.stdSimplex.objEquiv.symm (Category.comp_id θ))
    | _ + 1 => exact hom_unit_eq _ _
  · exact SSet.yonedaEquiv.apply_symm_apply a

/-- A simplicial set determined by labels on its edges, those on degenerate edges being
`false`. -/
def edgeLabels : SSet.{0} where
  obj k := {f : Fin (k.unop.len + 1) → Fin (k.unop.len + 1) → Bool // ∀ i j, j ≤ i → f i j = false}
  map θ := ↾fun f => ⟨fun i j => f.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j),
    fun _ _ h => f.2 _ _ (θ.unop.toOrderHom.monotone h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unlabelled simplices, the base point. -/
def edgeLabels.base : 𝟙_ SSet.{0} ⟶ edgeLabels where
  app _ := ↾fun _ => ⟨fun _ _ => false, fun _ _ _ => rfl⟩
  naturality _ _ _ := rfl

/-- The levels of a spectrum with level `1` the labelled edges and points elsewhere. -/
abbrev oneLevels (n : ℕ) : SSet.{0} :=
  match n with
  | 1 => edgeLabels
  | 0 => 𝟙_ SSet.{0}
  | _ + 2 => 𝟙_ SSet.{0}

/-- The base points of these levels. -/
def oneBase (n : ℕ) : 𝟙_ SSet.{0} ⟶ oneLevels n :=
  match n with
  | 1 => edgeLabels.base
  | 0 => 𝟙 _
  | _ + 2 => 𝟙 _

/-- The spectrum with level `1` the labelled edges and trivial structure maps. -/
abbrev atLevelOne : SSet.Spectrum.{0} :=
  SSet.Spectrum.mk oneLevels oneBase (fun n => toUnit _ ≫ oneBase (n + 1))
    (fun n => by rw [← Category.assoc, comp_toUnit])
    (fun n => by rw [← Category.assoc, comp_toUnit])

/-- The homotopy with the label `b` on the inner diagonal of the square over `true`. -/
def diagonal (b : Bool) : ((twoPoints ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ edgeLabels where
  app k := ↾fun p => ⟨fun i j => b && p.1.1.1 &&
      decide (SSet.stdSimplex.asOrderHom p.1.2 i = 0 ∧ SSet.stdSimplex.asOrderHom p.1.2 j = 1 ∧
        SSet.stdSimplex.asOrderHom p.2 i = 0 ∧ SSet.stdSimplex.asOrderHom p.2 j = 1),
    fun i j h => by
      have := (SSet.stdSimplex.asOrderHom p.2).monotone h
      rw [Bool.and_eq_false_iff]
      right
      rw [decide_eq_false_iff_not]
      rintro ⟨-, -, h0, h1⟩
      rw [h0, h1] at this
      exact absurd this (by decide)⟩
  naturality _ _ _ := rfl

/-- The labels of the diagonal homotopy away from the inner diagonal. -/
theorem diagonal_eq_false (b : Bool) {k : SimplexCategoryᵒᵖ}
    (q : (((twoPoints ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0}).obj k) (i j : Fin (k.unop.len + 1))
    (h : ¬(q.1.1.1 = true ∧ SSet.stdSimplex.asOrderHom q.1.2 i = 0 ∧
      SSet.stdSimplex.asOrderHom q.1.2 j = 1 ∧ SSet.stdSimplex.asOrderHom q.2 i = 0 ∧
        SSet.stdSimplex.asOrderHom q.2 j = 1)) :
    ((diagonal b).app k q).1 i j = false := by
  change (b && q.1.1.1 && decide _) = false
  rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  cases hs : q.1.1.1
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr fun h' => h ⟨hs, h'⟩

/-- The vertex with label `b`. -/
noncomputable def labelled (b : Bool) :
    (coherentMapsSpace zeroSphere atLevelOne) _⦋0⦌ where
  app n := toUnit _ ≫ oneBase n
  app_base n := by rw [← Category.assoc, comp_toUnit]
  homotopy n := match n with
    | 0 => diagonal b
    | _ + 1 => toUnit _
  homotopy_zero n := match n with
    | 0 => by
      ext k p
      apply Subtype.ext
      funext i j
      exact diagonal_eq_false b ((SSet.ι₀ : (twoPoints ⊗ Δ[0]) ⊗ Δ[1] ⟶ _).app k p) i j
        fun h => absurd (show (0 : Fin 2) = 1 from h.2.2.2.2) (by decide)
    | _ + 1 => hom_unit_eq _ _
  homotopy_one n := match n with
    | 0 => by
      ext k p
      apply Subtype.ext
      funext i j
      exact diagonal_eq_false b ((SSet.ι₁ : (twoPoints ⊗ Δ[0]) ⊗ Δ[1] ⟶ _).app k p) i j
        fun h => absurd (show (1 : Fin 2) = 0 from h.2.2.2.1) (by decide)
    | _ + 1 => hom_unit_eq _ _
  homotopy_base n := match n with
    | 0 => by
      ext k p
      apply Subtype.ext
      funext i j
      exact diagonal_eq_false b ((twoPoints.base ▷ Δ[0] ▷ Δ[1] ▷ Δ[1]).app k p) i j
        fun h => Bool.noConfusion (show false = true from h.1)
    | _ + 1 => hom_unit_eq _ _
  homotopy_boundary n := match n with
    | 0 => by
      ext k ⟨⟨z, e, he⟩, t⟩
      apply Subtype.ext
      funext i j
      exact diagonal_eq_false b ((((twoPoints ⊗ Δ[0]) ◁ (∂Δ[1]).ι) ▷ Δ[1]).app k ((z, ⟨e, he⟩), t))
        i j fun h => he fun c => by
          fin_cases c
          · exact ⟨i, h.2.1⟩
          · exact ⟨j, h.2.2.1⟩
    | _ + 1 => hom_unit_eq _ _

/-- The edge of the square over the point `true`. -/
def diagonalEdge : ((((twoPoints ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0})) _⦋1⦌ :=
  ((((true : Bool), SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)),
      SSet.stdSimplex.objEquiv.symm (𝟙 _)), SSet.stdSimplex.objEquiv.symm (𝟙 _))

/-- An edge of the interval that is not constant is the identity. -/
theorem eq_id_of_ne {e : (Δ[1] : SSet.{0}) _⦋1⦌}
    (h : SSet.stdSimplex.asOrderHom e 0 ≠ SSet.stdSimplex.asOrderHom e 1) :
    e = SSet.stdSimplex.objEquiv.symm (𝟙 _) := by
  have hm := (SSet.stdSimplex.asOrderHom e).monotone (show (0 : Fin 2) ≤ 1 by decide)
  apply SSet.stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  have key : ∀ a c : Fin 2, a ≤ c → a ≠ c → a = 0 ∧ c = 1 := by decide
  change SSet.stdSimplex.asOrderHom e i = i
  fin_cases i
  · exact (key _ _ hm h).1
  · exact (key _ _ hm h).2

/-- The level maps of every vertex are constant at the base point. -/
theorem app_eq_base (g : (coherentMapsSpace zeroSphere atLevelOne) _⦋0⦌) :
    ∀ n, g.app n = toUnit _ ≫ oneBase n := fun n => match n with
  | 0 => hom_unit_eq _ _
  | 1 => by
    have h : g.app 1 = (𝟙 (𝟙_ SSet.{0}) ▷ SSet.stdSimplex.obj ⦋0⦌) ≫ g.app 1 := by
      rw [id_whiskerRight, Category.id_comp]
    exact h.trans (g.app_base 1)
  | _ + 2 => hom_unit_eq _ _

/-- The edge labels of the homotopy of every vertex away from the inner diagonal. -/
theorem homotopy_eq_false (g : (coherentMapsSpace zeroSphere atLevelOne) _⦋0⦌)
    (q : ((((twoPoints ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0})) _⦋1⦌)
    (h : q.1.1.1 = false ∨
      SSet.stdSimplex.asOrderHom q.1.2 0 = SSet.stdSimplex.asOrderHom q.1.2 1 ∨
      SSet.stdSimplex.asOrderHom q.2 0 = SSet.stdSimplex.asOrderHom q.2 1) :
    ((g.homotopy 0).app (op ⦋1⦌) q).1 0 1 = false := by
  obtain ⟨⟨⟨s, z⟩, e⟩, t⟩ := q
  rcases h with h | h | h
  · obtain rfl : s = false := h
    exact congrArg (fun w : ((𝟙_ SSet.{0} ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ edgeLabels =>
      (w.app (op ⦋1⦌) (((PUnit.unit, z), e), t)).1 0 1) (g.homotopy_base 0)
  · have hb : e ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := fun hs => by
      obtain ⟨a, ha⟩ := hs 0
      obtain ⟨b, hb⟩ := hs 1
      have key : ∀ a b c : Fin 2, a = b → c = a ∨ c = b → c = a := by decide
      have h01 : ∀ c : Fin 2, c = 0 ∨ c = 1 := by decide
      rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp_all
    exact congrArg (fun w : ((twoPoints ⊗ Δ[0]) ⊗ ((∂Δ[1] : SSet.{0}))) ⊗ Δ[1] ⟶ edgeLabels =>
      (w.app (op ⦋1⦌) (((s, z), ⟨e, hb⟩), t)).1 0 1) (g.homotopy_boundary 0)
  · obtain ⟨c, rfl⟩ : ∃ c : Fin 2, t = SSet.stdSimplex.const 1 c (op ⦋1⦌) := by
      refine ⟨SSet.stdSimplex.asOrderHom t 0, SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))⟩
      fin_cases i
      · rfl
      · exact h.symm
    fin_cases c
    · refine (congrArg (fun w : (twoPoints ⊗ Δ[0]) ⊗ Δ[1] ⟶ edgeLabels =>
        (w.app (op ⦋1⦌) ((s, z), e)).1 0 1) (g.homotopy_zero 0)).trans ?_
      rw [app_eq_base g 1]
      rfl
    · exact congrArg (fun w : (twoPoints ⊗ Δ[0]) ⊗ Δ[1] ⟶ edgeLabels =>
        (w.app (op ⦋1⦌) ((s, z), e)).1 0 1) (g.homotopy_one 0)

/-- There are exactly two vertices: one for each label of the inner diagonal. -/
theorem nonempty_vertices_atLevelOne :
    Nonempty ((coherentMapsSpace zeroSphere atLevelOne) _⦋0⦌ ≃ Bool) := by
  refine ⟨
    { toFun := fun f => ((f.homotopy 0).app (op ⦋1⦌) diagonalEdge).1 0 1
      invFun := labelled
      left_inv := fun f => ?_
      right_inv := fun b => ?_ }⟩
  · refine CoherentSpectrumMap.ext (funext fun n => (app_eq_base f n).symm) (funext fun n => ?_)
    match n with
    | _ + 1 => exact hom_unit_eq _ _
    | 0 =>
      ext k p
      apply Subtype.ext
      funext i j
      by_cases hij : j ≤ i
      · exact ((((labelled _).homotopy 0).app k p).2 i j hij).trans
          (((f.homotopy 0).app k p).2 i j hij).symm
      let θ : k ⟶ op ⦋1⦌ := (SimplexCategory.mkOfLe i j (not_le.1 hij).le).op
      have key : ∀ g : (coherentMapsSpace zeroSphere atLevelOne) _⦋0⦌,
          ((g.homotopy 0).app k p).1 i j =
            ((g.homotopy 0).app (op ⦋1⦌)
              ((((twoPoints ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0}).map θ p)).1 0 1 := fun g =>
        (congrArg (fun y : edgeLabels _⦋1⦌ => y.1 0 1)
          (NatTrans.naturality_apply (g.homotopy 0) θ p)).symm
      refine (key _).trans (Eq.trans ?_ (key f).symm)
      generalize (((twoPoints ⊗ Δ[0]) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0}).map θ p = q
      by_cases h : q.1.1.1 = false ∨
          SSet.stdSimplex.asOrderHom q.1.2 0 = SSet.stdSimplex.asOrderHom q.1.2 1 ∨
          SSet.stdSimplex.asOrderHom q.2 0 = SSet.stdSimplex.asOrderHom q.2 1
      · exact (homotopy_eq_false _ q h).trans (homotopy_eq_false f q h).symm
      · obtain ⟨⟨⟨s, z⟩, e⟩, t⟩ := q
        simp only [not_or] at h
        obtain rfl : s = true := Bool.eq_true_of_not_eq_false h.1
        obtain rfl := eq_id_of_ne h.2.1
        obtain rfl := eq_id_of_ne h.2.2
        obtain rfl : z = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) :=
          SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
        exact (Bool.and_true _).trans (Bool.and_true _)
  · exact (Bool.and_true _).trans (Bool.and_true b)

/-- One of the two vertices is no map of spectra. -/
theorem labelled_true_ne_ofHom (f : zeroSphere ⟶ atLevelOne) :
    labelled true ≠ coherentMapsSpace.ofHom f := by
  intro h
  have h' : true = (((coherentMapsSpace.ofHom f).homotopy 0).app (op ⦋1⦌) diagonalEdge).1 0 1 :=
    congrArg (fun g : (coherentMapsSpace zeroSphere atLevelOne) _⦋0⦌ =>
      ((g.homotopy 0).app (op ⦋1⦌) diagonalEdge).1 0 1) h
  have hf : f.app 1 = oneBase 1 := (Category.id_comp _).symm.trans (f.base 1)
  have e : ((coherentMapsSpace.ofHom f).homotopy 0).app (op ⦋1⦌) diagonalEdge =
      (oneBase 1).app (op ⦋1⦌) PUnit.unit :=
    congrArg (fun w : 𝟙_ SSet.{0} ⟶ edgeLabels => w.app (op ⦋1⦌) PUnit.unit) hf
  rw [e] at h'
  exact Bool.noConfusion (show true = false from h')

/-- The space of maps has more vertices than there are maps of spectra: a coherent map need not
commute with the structure maps on the nose. -/
theorem exists_vertex_ne_ofHom :
    ∃ (E F : SSet.Spectrum.{0}) (g : (coherentMapsSpace E F) _⦋0⦌),
      ∀ f : E ⟶ F, g ≠ coherentMapsSpace.ofHom f :=
  ⟨zeroSphere, atLevelOne, labelled true, labelled_true_ne_ofHom⟩

/-- The classifying space of two elements: edge labels adding up around every triangle. -/
def classifyingTwo : SSet.{0} where
  obj k := {f : Fin (k.unop.len + 1) → Fin (k.unop.len + 1) → Bool //
    (∀ i j, j ≤ i → f i j = false) ∧ ∀ i j l, i ≤ j → j ≤ l → xor (f i j) (f j l) = f i l}
  map θ := ↾fun f => ⟨fun i j => f.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j),
    fun _ _ h => f.2.1 _ _ (θ.unop.toOrderHom.monotone h),
    fun _ _ _ h h' => f.2.2 _ _ _ (θ.unop.toOrderHom.monotone h) (θ.unop.toOrderHom.monotone h')⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The unlabelled simplices. -/
def classifyingTwo.base : 𝟙_ SSet.{0} ⟶ classifyingTwo where
  app _ := ↾fun _ => ⟨fun _ _ => false, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  naturality _ _ _ := rfl

/-- The loop of the other element: the edges that go from one end of the interval to the other. -/
def classifyingTwo.loop : twoPoints ⊗ Δ[1] ⟶ classifyingTwo where
  app k := ↾fun p => ⟨fun i j => p.1 && decide (SSet.stdSimplex.asOrderHom p.2 i = 0 ∧
      SSet.stdSimplex.asOrderHom p.2 j = 1),
    fun i j h => by
      rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact Or.inr fun h' =>
        absurd (h'.2 ▸ h'.1 ▸ (SSet.stdSimplex.asOrderHom p.2).monotone h) (by decide),
    fun i j l h h' => by
      have key : ∀ (s : Bool) (a b c : Fin 2), a ≤ b → b ≤ c →
          xor (s && decide (a = 0 ∧ b = 1)) (s && decide (b = 0 ∧ c = 1)) =
            (s && decide (a = 0 ∧ c = 1)) := by decide
      exact key _ _ _ _ ((SSet.stdSimplex.asOrderHom p.2).monotone h)
        ((SSet.stdSimplex.asOrderHom p.2).monotone h')⟩
  naturality _ _ _ := rfl

/-- The levels two points, their classifying space, and points. -/
abbrev loopLevels (n : ℕ) : SSet.{0} :=
  match n with
  | 0 => twoPoints
  | 1 => classifyingTwo
  | _ + 2 => 𝟙_ SSet.{0}

/-- The base points of these levels. -/
def loopBase (n : ℕ) : 𝟙_ SSet.{0} ⟶ loopLevels n :=
  match n with
  | 0 => twoPoints.base
  | 1 => classifyingTwo.base
  | _ + 2 => 𝟙 _

/-- The structure maps of these levels. -/
def loopStructMap (n : ℕ) : loopLevels n ⊗ Δ[1] ⟶ loopLevels (n + 1) :=
  match n with
  | 0 => classifyingTwo.loop
  | _ + 1 => toUnit _

/-- A spectrum with a structure map that is not constant: two points, and their classifying space
with the loop of the other element. -/
abbrev loopSpectrum : SSet.Spectrum.{0} :=
  SSet.Spectrum.mk loopLevels loopBase loopStructMap
    (fun n => match n with
      | 0 => by
        ext k p
        apply Subtype.ext
        funext i j
        rfl
      | _ + 1 => hom_unit_eq _ _)
    (fun n => match n with
      | 0 => by
        ext k ⟨s, e, he⟩
        apply Subtype.ext
        funext i j
        change (s && decide _) = false
        rw [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        exact Or.inr fun h => he fun c => by
          fin_cases c
          · exact ⟨i, h.1⟩
          · exact ⟨j, h.2⟩
      | _ + 1 => hom_unit_eq _ _)

/-- The levels of a coherent map are tied by the structure maps: over the identity of level `1`,
level `0` is not the zero map. -/
theorem app_zero_ne_of_app_one (g : (coherentMapsSpace loopSpectrum loopSpectrum) _⦋0⦌)
    (h₁ : g.app 1 = fst _ _) : g.app 0 ≠ toUnit _ ≫ loopBase 0 := by
  intro h₀
  let z : ∀ m : ℕ, (SSet.stdSimplex.obj ⦋0⦌ : SSet.{0}) _⦋m⦌ := fun m =>
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)
  let val : ((Δ[1] : SSet.{0}) _⦋1⦌) → ((Δ[1] : SSet.{0}) _⦋1⦌) → Bool := fun e t =>
    ((g.homotopy 0).app (op ⦋1⦌) ((((true : Bool), z 1), e), t)).1 0 1
  let i₁ : (Δ[1] : SSet.{0}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let c : Fin 2 → (Δ[1] : SSet.{0}) _⦋1⦌ := fun a => SSet.stdSimplex.const 1 a (op ⦋1⦌)
  have hstart : val i₁ (c 0) = true := by
    refine (congrArg (fun w : (twoPoints ⊗ SSet.stdSimplex.obj ⦋0⦌) ⊗ Δ[1] ⟶ classifyingTwo =>
      (w.app (op ⦋1⦌) (((true : Bool), z 1), i₁)).1 0 1) (g.homotopy_zero 0)).trans ?_
    rw [h₁]
    rfl
  have hend : val i₁ (c 1) = false := by
    refine (congrArg (fun w : (twoPoints ⊗ SSet.stdSimplex.obj ⦋0⦌) ⊗ Δ[1] ⟶ classifyingTwo =>
      (w.app (op ⦋1⦌) (((true : Bool), z 1), i₁)).1 0 1) (g.homotopy_one 0)).trans ?_
    rw [h₀]
    rfl
  have hside : ∀ a : Fin 2, val (c a) i₁ = false := fun a => by
    have hb : c a ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := fun hs => by
      obtain ⟨x, hx⟩ := hs 0
      obtain ⟨y, hy⟩ := hs 1
      exact absurd ((show a = 0 from hx).symm.trans (show a = 1 from hy)) (by decide)
    exact congrArg (fun w : ((twoPoints ⊗ SSet.stdSimplex.obj ⦋0⦌) ⊗ (∂Δ[1] : SSet.{0})) ⊗ Δ[1] ⟶
      classifyingTwo => (w.app (op ⦋1⦌) ((((true : Bool), z 1), ⟨c a, hb⟩), i₁)).1 0 1)
      (g.homotopy_boundary 0)
  let tri : Bool → (Δ[1] : SSet.{0}) _⦋2⦌ := fun b =>
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨if b then ![0, 1, 1] else ![0, 0, 1], by cases b <;> decide⟩)
  let edge : Fin 3 → (Δ[1] : SSet.{0}) _⦋2⦌ → (Δ[1] : SSet.{0}) _⦋1⦌ := fun i x =>
    (Δ[1] : SSet.{0}).map (SimplexCategory.δ i).op x
  have face : ∀ (x y : (Δ[1] : SSet.{0}) _⦋2⦌) (i : Fin 3),
      ((g.homotopy 0).app (op ⦋2⦌) ((((true : Bool), z 2), x), y)).1
          ((SimplexCategory.δ i).toOrderHom 0) ((SimplexCategory.δ i).toOrderHom 1) =
        val (edge i x) (edge i y) := fun x y i => by
    let q : ((((twoPoints ⊗ SSet.stdSimplex.obj ⦋0⦌) ⊗ Δ[1]) ⊗ Δ[1] : SSet.{0})) _⦋2⦌ :=
      ((((true : Bool), z 2), x), y)
    exact (congrArg (fun v : classifyingTwo _⦋1⦌ => v.1 0 1)
      (NatTrans.naturality_apply (g.homotopy 0) (SimplexCategory.δ i).op q)).symm
  have sum : ∀ x y : (Δ[1] : SSet.{0}) _⦋2⦌,
      xor (val (edge 2 x) (edge 2 y)) (val (edge 0 x) (edge 0 y)) = val (edge 1 x) (edge 1 y) :=
    fun x y => by
      rw [← face, ← face, ← face]
      exact ((g.homotopy 0).app (op ⦋2⦌) ((((true : Bool), z 2), x), y)).2.2 0 1 2
        (by decide) (by decide)
  have ext₁ : ∀ a b : (Δ[1] : SSet.{0}) _⦋1⦌,
      SSet.stdSimplex.asOrderHom a 0 = SSet.stdSimplex.asOrderHom b 0 →
      SSet.stdSimplex.asOrderHom a 1 = SSet.stdSimplex.asOrderHom b 1 → a = b := fun a b h h' => by
    apply SSet.stdSimplex.objEquiv.injective
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i
    · exact h
    · exact h'
  have s₁ := sum (tri true) (tri false)
  have s₂ := sum (tri false) (tri true)
  rw [ext₁ (edge 2 (tri true)) i₁ rfl rfl, ext₁ (edge 2 (tri false)) (c 0) rfl rfl,
    ext₁ (edge 0 (tri true)) (c 1) rfl rfl, ext₁ (edge 0 (tri false)) i₁ rfl rfl,
    ext₁ (edge 1 (tri true)) i₁ rfl rfl, ext₁ (edge 1 (tri false)) i₁ rfl rfl] at s₁ s₂
  rw [hstart, hside 1] at s₁
  rw [hside 0, hend] at s₂
  exact Bool.noConfusion (s₁.trans s₂.symm)

/-- The zero map of the spectrum to itself. -/
def loopZero : loopSpectrum ⟶ loopSpectrum :=
  SSet.Spectrum.Hom.mk (fun n => toUnit _ ≫ loopBase n)
    (fun n => by
      rw [← Category.assoc, comp_toUnit, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp])
    (fun n => by
      rw [← Category.assoc, comp_toUnit, comp_whiskerRight, Category.assoc, loopSpectrum.σ_base,
        ← Category.assoc, comp_toUnit])

/-- The identity and the zero map lie in different path components. -/
theorem π₀_mk_ofHom_id_ne_zero :
    SSet.π₀.mk (coherentMapsSpace.ofHom (𝟙 loopSpectrum)) ≠
      SSet.π₀.mk (coherentMapsSpace.ofHom loopZero) := by
  intro h
  rw [SSet.π₀.mk_eq_mk_iff] at h
  let v : (coherentMapsSpace loopSpectrum loopSpectrum) _⦋0⦌ → Bool := fun g =>
    (g.app 0).app (op ⦋0⦌) ((true : Bool), SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have key : ∀ a b, Relation.EqvGen (fun x y => Nonempty (SSet.Edge x y)) a b → v a = v b := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨e, he₁, he₀⟩ := hab.some
      subst he₁ he₀
      have hd : ∀ i : Fin 2,
          v ((coherentMapsSpace loopSpectrum loopSpectrum).map (SimplexCategory.δ i).op e) =
            (e.app 0).app (op ⦋0⦌) ((true : Bool),
              (SSet.stdSimplex.map (SimplexCategory.δ i)).app (op ⦋0⦌)
                (SSet.stdSimplex.objEquiv.symm (𝟙 _))) := fun _ => rfl
      have hn : ∀ i : Fin 2,
          (e.app 0).app (op ⦋0⦌) ((true : Bool),
              (SSet.stdSimplex.map (SimplexCategory.δ i)).app (op ⦋0⦌)
                (SSet.stdSimplex.objEquiv.symm (𝟙 _))) =
            (e.app 0).app (op ⦋1⦌) ((true : Bool), SSet.stdSimplex.objEquiv.symm (𝟙 _)) := fun i =>
        (congrArg (fun q => (e.app 0).app (op ⦋0⦌) ((true : Bool), q))
          (SSet.stdSimplex.objEquiv.injective
            ((Category.id_comp _).trans (Category.comp_id _).symm))).trans
          (NatTrans.naturality_apply (e.app 0) (SimplexCategory.δ i).op
            (((true : Bool), SSet.stdSimplex.objEquiv.symm (𝟙 _)) :
              (twoPoints ⊗ SSet.stdSimplex.obj ⦋1⦌) _⦋1⦌))
      exact ((hd 1).trans (hn 1)).trans ((hd 0).trans (hn 0)).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact Bool.noConfusion (show true = false from key _ _ h)

/-- The levels of a spectrum moved up by one, with a point below. -/
abbrev padLevels (E : SSet.Spectrum.{u}) (n : ℕ) : SSet.{u} :=
  match n with
  | 0 => 𝟙_ SSet.{u}
  | m + 1 => E.X m

/-- A spectrum moved up by one level. -/
abbrev pad (E : SSet.Spectrum.{u}) : SSet.Spectrum.{u} :=
  SSet.Spectrum.mk (padLevels E)
    (fun n => match n with
      | 0 => 𝟙 _
      | m + 1 => E.base m)
    (fun n => match n with
      | 0 => toUnit _ ≫ E.base 0
      | m + 1 => E.σ m)
    (fun n => match n with
      | 0 => by rw [← Category.assoc, comp_toUnit]
      | m + 1 => E.σ_base m)
    (fun n => match n with
      | 0 => by rw [← Category.assoc, comp_toUnit]
      | m + 1 => E.σ_boundary m)

/-- Coherent families between spectra moved up by one level are those between the spectra. -/
noncomputable def padEquiv (E F : SSet.Spectrum.{u}) (K : SSet.{u}) :
    CoherentSpectrumMap (pad E) (pad F) K ≃ CoherentSpectrumMap E F K where
  toFun c :=
    { app := fun n => c.app (n + 1)
      app_base := fun n => c.app_base (n + 1)
      homotopy := fun n => c.homotopy (n + 1)
      homotopy_zero := fun n => c.homotopy_zero (n + 1)
      homotopy_one := fun n => c.homotopy_one (n + 1)
      homotopy_base := fun n => c.homotopy_base (n + 1)
      homotopy_boundary := fun n => c.homotopy_boundary (n + 1) }
  invFun d :=
    { app := fun n => match n with
        | 0 => toUnit _
        | m + 1 => d.app m
      app_base := fun n => match n with
        | 0 => hom_unit_eq _ _
        | m + 1 => d.app_base m
      homotopy := fun n => match n with
        | 0 => toUnit _ ≫ F.base 0
        | m + 1 => d.homotopy m
      homotopy_zero := fun n => match n with
        | 0 => by
          ext l p
          exact (congrArg (fun w : 𝟙_ SSet.{u} ⊗ K ⟶ F.X 0 => w.app l (PUnit.unit, p.1.2))
            (d.app_base 0)).symm
        | m + 1 => d.homotopy_zero m
      homotopy_one := fun n => match n with
        | 0 => by ext l p; rfl
        | m + 1 => d.homotopy_one m
      homotopy_base := fun n => match n with
        | 0 => by ext l p; rfl
        | m + 1 => d.homotopy_base m
      homotopy_boundary := fun n => match n with
        | 0 => by ext l p; rfl
        | m + 1 => d.homotopy_boundary m }
  left_inv c := by
    refine CoherentSpectrumMap.ext (funext fun n => ?_) (funext fun n => ?_)
    · match n with
      | 0 => exact hom_unit_eq _ _
      | m + 1 => rfl
    · match n with
      | 0 =>
        ext l ⟨⟨⟨x, κ⟩, e⟩, t⟩
        exact (congrArg (fun w : ((𝟙_ SSet.{u} ⊗ K) ⊗ Δ[1]) ⊗ Δ[1] ⟶ F.X 0 =>
          w.app l (((x, κ), e), t)) (c.homotopy_base 0)).symm
      | m + 1 => rfl
  right_inv d := rfl

/-- No level is special: moving both spectra up by one level leaves the space of maps as it is. -/
theorem nonempty_iso_pad (E F : SSet.Spectrum.{u}) :
    Nonempty (coherentMapsSpace (pad E) (pad F) ≅ coherentMapsSpace E F) :=
  ⟨NatIso.ofComponents (fun _ => (padEquiv E F _).toIso) fun _ => rfl⟩

/-- A spectrum moved up by `m` levels. -/
def padBy (E : SSet.Spectrum.{u}) (m : ℕ) : SSet.Spectrum.{u} :=
  match m with
  | 0 => E
  | k + 1 => pad (padBy E k)

/-- In every level the homotopy carries the two labels: out of two points in level `m` into the
labelled edges in level `m + 1` there are exactly two vertices. -/
theorem nonempty_vertices_padBy (m : ℕ) :
    Nonempty ((coherentMapsSpace (padBy zeroSphere m) (padBy atLevelOne m)) _⦋0⦌ ≃ Bool) := by
  induction m with
  | zero => exact nonempty_vertices_atLevelOne
  | succ m ih => exact ih.map (padEquiv _ _ _).trans

/-- Into a spectrum with Kan levels, weakly equivalent sources have weakly equivalent spaces of
maps. -/
theorem isWeakEquivalence_restriction_source {E E' F : SSet.Spectrum.{u}} (g : E ⟶ E')
    (hg : ∀ n, IsWeakEquivalence (g.app n)) (hF : ∀ n, SSet.KanComplex (F.X n)) :
    IsWeakEquivalence (coherentMapsSpace.restriction g F) :=
  coherentMapsSpace.isWeakEquivalence_restriction g hg hF

/-- Maps out of the free spectrum at the level `n` are the level `n`, up to weak equivalence. -/
theorem exists_isWeakEquivalence_free {F : SSet.Spectrum.{u}}
    (hF : ∀ m, SSet.KanComplex (F.X m)) (n : ℕ) :
    ∃ e : coherentMapsSpace (FreeSpectrum.obj n) F ⟶ F.X n, IsWeakEquivalence e :=
  ⟨evalLevel F n, isWeakEquivalence_evalLevel hF n⟩

/-- Into the Ω-spectrum of `Y`, the components of the space of maps out of the simplicial sphere
spectrum that starts in the level `n` are the stable homotopy group `π_(-n) Y`. -/
theorem nonempty_π₀_free_equiv_homotopyGroup (Y : SequentialSpectrum.{0}) (n : ℕ) :
    Nonempty ((coherentMapsSpace (FreeSpectrum.obj n) (simplicialStabilisation.obj Y)).π₀ ≃
      Y.homotopyGroup (-(n : ℤ))) := by
  obtain ⟨e⟩ := SpectrumStabilisationSanity.nonempty_π₀_level_equiv_homotopyGroup Y n
  exact ⟨(Equiv.ofBijective _ (isWeakEquivalence_evalLevel
    (SpectrumStabilisationSanity.kanComplex_stabilisation Y) n).bijective_mapπ₀).trans e⟩

/-- Out of the sphere spectrum they are the maps `[S, Y]` of the homotopy category of spectra. -/
theorem nonempty_π₀_free_equiv_homotopyClasses (Y : SequentialSpectrum.{0}) :
    Nonempty ((coherentMapsSpace (FreeSpectrum.obj 0) (simplicialStabilisation.obj Y)).π₀ ≃
      SequentialSpectrum.HomotopyClasses SequentialSpectrum.sphereSpectrum.{0} Y) := by
  obtain ⟨e⟩ := nonempty_π₀_free_equiv_homotopyGroup Y 0
  exact ⟨e.trans (SequentialSpectrum.sphereHomotopyClassesEquiv Y).symm⟩

/-- Into the stabilised sphere spectrum there is more than one component out of the sphere, and
one only out of a desuspended sphere. -/
theorem π₀_free_sphereSpectrum :
    Nontrivial (coherentMapsSpace (FreeSpectrum.obj 0)
        (simplicialStabilisation.obj SequentialSpectrum.sphereSpectrum.{0})).π₀ ∧
      ∀ n : ℕ, 0 < n → Subsingleton (coherentMapsSpace (FreeSpectrum.obj n)
        (simplicialStabilisation.obj SequentialSpectrum.sphereSpectrum.{0})).π₀ := by
  refine ⟨?_, fun n hn => ?_⟩
  · have := SpectrumStabilisationSanity.π₀_level_sphereSpectrum.1
    exact (Equiv.ofBijective _ (isWeakEquivalence_evalLevel
      (SpectrumStabilisationSanity.kanComplex_stabilisation _) 0).bijective_mapπ₀).nontrivial
  · have := SpectrumStabilisationSanity.π₀_level_sphereSpectrum.2 n hn
    exact (Equiv.ofBijective _ (isWeakEquivalence_evalLevel
      (SpectrumStabilisationSanity.kanComplex_stabilisation _) n).bijective_mapπ₀).subsingleton

/-- The Ω-spectrum of a spectrum of spaces, as a target of the mapping space. -/
noncomputable def stabilised (Y : SequentialSpectrum.{u}) : SSet.Spectrum.OmegaSpectrum.{u} :=
  ⟨simplicialStabilisation.obj Y, isOmegaSpectrum_simplicialStabilisation Y⟩

/-- Two points in the level `0` below points are no Ω-spectrum: their adjoint structure map
identifies the two. -/
theorem not_isOmegaSpectrum_zeroSphere : ¬ SSet.Spectrum.IsOmegaSpectrum zeroSphere := by
  intro h
  let value : SSet.π₀ twoPoints → Bool :=
    SSet.π₀.lift (fun b => (b : Bool)) fun _ _ e => e.src_eq.symm.trans e.tgt_eq
  have hsub : ∀ k, Subsingleton
      ((SSet.SymmetricSpectrum.loopLevel (zeroLevels twoPoints 1) (𝟙 _)).obj k) :=
    fun k => ⟨fun a b => Subtype.ext (hom_unit_eq _ _)⟩
  have e : SSet.π₀.mk (X := twoPoints) (true : Bool) = SSet.π₀.mk (X := twoPoints) (false : Bool) :=
    ((HomotopyColimitSanity.isWeakEquivalence_iff_higherCat _).1 (h 0).2).bijective_mapπ₀.1
      (congrArg SSet.π₀.mk ((hsub _).elim _ _))
  exact Bool.noConfusion (congrArg value e)

/-- The space of maps into an Ω-spectrum is a Kan complex. -/
theorem kanComplex_spectrumMappingSpace (E : SSet.Spectrum.{u})
    (F : SSet.Spectrum.OmegaSpectrum.{u}) : SSet.KanComplex (spectrumMappingSpace E F) :=
  coherentMapsSpace.kanComplex (fun n => (F.property n).1) E

/-- Level equivalences of sources and of Ω-spectrum targets give weak equivalences: the space
depends on the two homotopy types only. -/
theorem isWeakEquivalence_spectrumMappingSpace {E E' : SSet.Spectrum.{u}}
    {F F' : SSet.Spectrum.OmegaSpectrum.{u}} (g : E ⟶ E') (hg : ∀ n, IsWeakEquivalence (g.app n))
    (h : F.obj ⟶ F'.obj) (hh : ∀ n, IsWeakEquivalence (h.app n)) :
    IsWeakEquivalence (coherentMapsSpace.restriction g F.obj :
        spectrumMappingSpace E' F ⟶ spectrumMappingSpace E F) ∧
      IsWeakEquivalence (coherentMapsSpace.map E h :
        spectrumMappingSpace E F ⟶ spectrumMappingSpace E F') :=
  ⟨coherentMapsSpace.isWeakEquivalence_restriction g hg fun n => (F.property n).1,
    coherentMapsSpace.isWeakEquivalence_map E h (fun n => (F.property n).1)
      (fun n => (F'.property n).1) hh⟩

/-- **`π₀` of the space is `[E, Y]`**: for every source the components of the maps into `LY` are
the maps out of the realised source in the stable homotopy category. -/
theorem nonempty_π₀_spectrumMappingSpace_equiv_homotopyClasses (E : SSet.Spectrum.{0})
    (Y : SequentialSpectrum.{0}) :
    Nonempty ((spectrumMappingSpace E (stabilised Y)).π₀ ≃
      SequentialSpectrum.HomotopyClasses (spectrumRealisation.obj E) Y) :=
  ⟨Equiv.ofBijective _ (coherentMapsSpace.bijective_homotopyMap E Y)⟩

/-- Out of the free spectrum at the level `n` into `LY` the components are `π_(-n) Y`. -/
theorem nonempty_π₀_spectrumMappingSpace_free (Y : SequentialSpectrum.{0}) (n : ℕ) :
    Nonempty ((spectrumMappingSpace (FreeSpectrum.obj n) (stabilised Y)).π₀ ≃
      Y.homotopyGroup (-(n : ℤ))) :=
  nonempty_π₀_free_equiv_homotopyGroup Y n

/-- From the sphere to the stabilised sphere there are at least two components, from a
desuspended sphere one. -/
theorem π₀_spectrumMappingSpace_sphereSpectrum :
    Nontrivial (spectrumMappingSpace (FreeSpectrum.obj 0)
        (stabilised SequentialSpectrum.sphereSpectrum.{0})).π₀ ∧
      ∀ n : ℕ, 0 < n → Subsingleton (spectrumMappingSpace (FreeSpectrum.obj n)
        (stabilised SequentialSpectrum.sphereSpectrum.{0})).π₀ :=
  π₀_free_sphereSpectrum

/-- It is no set: two points in the level `0` have edges of maps with different ends. -/
theorem exists_edge_spectrumMappingSpace :
    ∃ e : (spectrumMappingSpace (singularSpectrum.obj IndiscreteSpectrum.twoAtZero)
        (stabilised IndiscreteSpectrum.indiscrete)) _⦋1⦌,
      (spectrumMappingSpace (singularSpectrum.obj IndiscreteSpectrum.twoAtZero)
          (stabilised IndiscreteSpectrum.indiscrete)).map (SimplexCategory.δ (0 : Fin 2)).op e ≠
        (spectrumMappingSpace (singularSpectrum.obj IndiscreteSpectrum.twoAtZero)
          (stabilised IndiscreteSpectrum.indiscrete)).map (SimplexCategory.δ (1 : Fin 2)).op e :=
  ⟨_, IndiscreteSpectrum.bumpEdge_ends_ne⟩

/-- **`[X, Y]` is `π₀` of the space of maps**: the components are the maps `|E| → |F|` of the
homotopy category.  The vertex of a map of spectra goes to the class of that map and the bijection
is natural in both spectra. -/
theorem exists_natural_equiv_π₀_homotopyClasses :
    ∃ e : ∀ (E : SSet.Spectrum.{0}) (F : SSet.Spectrum.OmegaSpectrum.{0}),
        SSet.π₀ (spectrumMappingSpace E F) ≃
          SequentialSpectrum.HomotopyClasses (spectrumRealisation.obj E)
            (spectrumRealisation.obj F.obj),
      (∀ {E : SSet.Spectrum.{0}} (F : SSet.Spectrum.OmegaSpectrum.{0}) (f : E ⟶ F.obj),
          e E F (SSet.π₀.mk (coherentMapsSpace.ofHom f)) =
            SequentialSpectrum.toHomotopyCategory.map (spectrumRealisation.map f)) ∧
        (∀ {E E' : SSet.Spectrum.{0}} (F : SSet.Spectrum.OmegaSpectrum.{0}) (h : E ⟶ E')
          (c : SSet.π₀ (spectrumMappingSpace E' F)),
          e E F (SSet.mapπ₀ (coherentMapsSpace.restriction h F.obj) c) =
            SequentialSpectrum.toHomotopyCategory.map (spectrumRealisation.map h) ≫ e E' F c) ∧
        ∀ {E : SSet.Spectrum.{0}} (F F' : SSet.Spectrum.OmegaSpectrum.{0}) (g : F.obj ⟶ F'.obj)
          (c : SSet.π₀ (spectrumMappingSpace E F)),
          e E F' (SSet.mapπ₀ (coherentMapsSpace.map E g) c) =
            e E F c ≫ SequentialSpectrum.toHomotopyCategory.map (spectrumRealisation.map g) :=
  ⟨fun E F => coherentMapsSpace.omegaClassesEquiv E F.property,
    fun _ f => coherentMapsSpace.omegaHomotopyMap_ofHom f,
    fun _ h c => coherentMapsSpace.omegaHomotopyMap_restriction h c,
    fun _ _ g c => coherentMapsSpace.omegaHomotopyMap_map g c⟩

/-- **The universal property (6.7)**: the homotopy classes of maps from `L` to the space of maps
are the maps `|E ∧ L₊| → |F|` of the homotopy category, naturally in `L` and in both spectra. -/
theorem exists_natural_equiv_smash :
    ∃ e : ∀ (E : SSet.Spectrum.{0}) (F : SSet.Spectrum.OmegaSpectrum.{0}) (L : SSet.{0}),
        HomotopyClass L (spectrumMappingSpace E F) ≃
          SequentialSpectrum.HomotopyClasses (spectrumRealisation.obj (SpectrumSmash.obj E L))
            (spectrumRealisation.obj F.obj),
      (∀ {E E' : SSet.Spectrum.{0}} (F : SSet.Spectrum.OmegaSpectrum.{0}) {L L' : SSet.{0}}
          (g : E ⟶ E') (ψ : L ⟶ L') (c : HomotopyClass L' (spectrumMappingSpace E' F)),
          e E F L (HomotopyClass.postcomp L (coherentMapsSpace.restriction g F.obj)
              (HomotopyClass.precomp ψ _ c)) =
            SequentialSpectrum.toHomotopyCategory.map
              (spectrumRealisation.map (SpectrumSmash.map g ψ)) ≫ e E' F L' c) ∧
        ∀ {E : SSet.Spectrum.{0}} (F F' : SSet.Spectrum.OmegaSpectrum.{0}) {L : SSet.{0}}
          (g : F.obj ⟶ F'.obj) (c : HomotopyClass L (spectrumMappingSpace E F)),
          e E F' L (HomotopyClass.postcomp L (coherentMapsSpace.map E g) c) =
            e E F L c ≫ SequentialSpectrum.toHomotopyCategory.map (spectrumRealisation.map g) :=
  ⟨fun E F L => SpectrumSmash.omegaMapsEquiv E F.property L,
    fun F _ _ g ψ c => SpectrumSmash.omegaMapsEquiv_restriction F.property g ψ c,
    fun F F' _ g c => SpectrumSmash.omegaMapsEquiv_map F.property F'.property g c⟩

/-- The space of maps does not see the low levels of the source: restriction along a map that is
an isomorphism from some level on is a weak equivalence. -/
theorem isWeakEquivalence_restriction_above {E E' : SSet.Spectrum.{0}}
    (F : SSet.Spectrum.OmegaSpectrum.{0}) (g : E ⟶ E') (N : ℕ)
    (hg : ∀ n, N ≤ n → IsIso (g.app n)) :
    IsWeakEquivalence (coherentMapsSpace.restriction g F.obj :
      spectrumMappingSpace E' F ⟶ spectrumMappingSpace E F) :=
  coherentMapsSpace.isWeakEquivalence_restriction_of_isIso_above F.property g N hg

/-- The base points, as a map out of the spectrum of points. -/
def fromPoint (E : SSet.Spectrum.{u}) : point ⟶ E :=
  SSet.Spectrum.Hom.mk E.base (fun _ => Category.id_comp _) fun n => (E.σ_base n).symm

/-- Out of `zeroSphere` the space of maps is weakly equivalent to the one out of the spectrum of
points, which has one simplex in every degree by `nonempty_unique_simplices_from_point`.  Compare
`nonempty_simplices_atLevelZero`. -/
theorem isWeakEquivalence_restriction_zeroSphere (F : SSet.Spectrum.OmegaSpectrum.{0}) :
    IsWeakEquivalence (coherentMapsSpace.restriction (fromPoint zeroSphere) F.obj :
      spectrumMappingSpace zeroSphere F ⟶ spectrumMappingSpace point F) :=
  isWeakEquivalence_restriction_above F _ 1 fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact inferInstanceAs (IsIso (𝟙 (𝟙_ SSet.{0})))

end SpectrumMappingSpaceSanity

end CobordismProgram
