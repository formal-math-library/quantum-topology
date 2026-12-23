/-
Open topological conformal field theories over changing sets of branes.
-/
import Canon.ChainFactorization.TCFT
import Canon.Lemmas.ChainFactorization.ChangeOfBranes.Chains

/-!
# Changing the set of branes

A map `f : Λ → Λ'` of sets of branes gives a functor `f_* : O^d_Λ → O^d_Λ'` that applies it to the
branes of objects and of surfaces.  An open theory carries its set of branes along; a morphism of
theories is a map of branes together with a morphism into the restriction along `f_*`.  The
theories with a fixed set of branes and the morphisms over its identity are `OpenTCFT`.

## Main definitions

* `ChainFactorization.OpenClosed.mapBranes`, `ChainFactorization.Open.mapBranes`: the functors.
* `ChainFactorization.OpenTCFTOverBranes`: open theories with all maps of branes.
-/

universe w u

noncomputable section

namespace ChainFactorization

open CategoryTheory ChainDGCategory DGSymmetricMonoidalCategory
open CellList (glueChain)

section Functors

variable {K : Type w} [Field K] [CharZero K] {d : ℤ} {L L' : Type u}

/-- The underlying functor of a map of branes on `OC^d_Λ`. -/
abbrev OpenClosed.branesFunctor (f : L → L') : OpenClosed K d L ⥤ OpenClosed K d L' where
  obj X := ⟨mapBoundary f X.boundary⟩
  map x := mapChains f K d x
  map_id X := mapChains_surfaceRelabel f (BoundaryIso.refl X.boundary)
  map_comp x y := mapChains_glueChain f x y

/-- The functor `f_* : OC^d_Λ → OC^d_Λ'` of a map `f : Λ → Λ'` of sets of branes: it applies `f`
to the branes of boundary types and of free boundaries, and keeps the numbering.

See more: costello-tcft-calabi-yau p.28
Convention: on the cellular chains `f` is applied to the branes recorded in a cell; as the comparison map, a union of relabelled boundary types and the relabelled union differ only by strips and thin annuli in place. -/
def OpenClosed.mapBranes (f : L → L') :
    DGSymmetricMonoidalFunctor K (OpenClosed K d L) (OpenClosed K d L') where
  toFunctor := OpenClosed.branesFunctor f
  map_add x y := map_add (mapChains f K d) x y
  map_smul r x := map_smul (mapChains f K d) r x
  map_mem h := mapChains_mem f h
  map_d x := mapChains_boundaryChain f x
  μ X Y := surfaceRelabel K d (BoundaryIso.unionMapBranes f X.boundary Y.boundary)
  μ_mem _ _ := ⟨surfaceRelabel_mem _, boundaryChain_surfaceRelabel _⟩
  μ_natural x y := mapChains_unionChains f x y
  associativity X Y Z := by
    show glueChain K d (((mapBoundary f X.boundary).union (mapBoundary f Y.boundary)).union
        (mapBoundary f Z.boundary)) _
        (mapBoundary f (X.boundary.union (Y.boundary.union Z.boundary))) _
        (glueChain K d _ (mapBoundary f ((X.boundary.union Y.boundary).union Z.boundary))
          _ _ _) =
      glueChain K d _ _ _ _ (glueChain K d _ _ _ _ _)
    exact surfaceRelabel_unionMapBranes_assoc f X.boundary Y.boundary Z.boundary
  symmetry X Y := surfaceRelabel_unionMapBranes_swap f X.boundary Y.boundary

/-- The functor `f_* : O^d_Λ → O^d_Λ'` of a map of sets of branes: that of `OC^d_Λ` on the open
boundary types.

See more: costello-tcft-calabi-yau p.27
Convention: `O^d_Λ` is the cellular model `Open` of p. 34; the map of branes is applied to its boundary types and cells. -/
def Open.mapBranes (f : L → L') : DGSymmetricMonoidalFunctor K (Open K d L) (Open K d L') where
  obj X := ⟨(OpenClosed.mapBranes f).obj X.obj, X.property⟩
  map x := ObjectProperty.homMk ((OpenClosed.mapBranes f).map x.hom)
  map_id X := InducedCategory.hom_ext ((OpenClosed.mapBranes f).map_id X.obj)
  map_comp x y := InducedCategory.hom_ext ((OpenClosed.mapBranes f).map_comp x.hom y.hom)
  map_add x y := InducedCategory.hom_ext ((OpenClosed.mapBranes f).map_add x.hom y.hom)
  map_smul r x := InducedCategory.hom_ext ((OpenClosed.mapBranes f).map_smul r x.hom)
  map_mem h := (OpenClosed.mapBranes f).map_mem h
  map_d x := InducedCategory.hom_ext ((OpenClosed.mapBranes f).map_d x.hom)
  μ X Y := ObjectProperty.homMk ((OpenClosed.mapBranes f).μ X.obj Y.obj)
  μ_mem X Y := ⟨((OpenClosed.mapBranes f).μ_mem X.obj Y.obj).1,
    InducedCategory.hom_ext ((OpenClosed.mapBranes f).μ_mem X.obj Y.obj).2⟩
  μ_natural x y := InducedCategory.hom_ext ((OpenClosed.mapBranes f).μ_natural x.hom y.hom)
  associativity X Y Z :=
    InducedCategory.hom_ext ((OpenClosed.mapBranes f).associativity X.obj Y.obj Z.obj)
  symmetry X Y := InducedCategory.hom_ext ((OpenClosed.mapBranes f).symmetry X.obj Y.obj)

/-- The comparison maps are isomorphisms, so `f_*` is h-split and restriction along it takes
theories to theories. -/
theorem Open.isHSplit_mapBranes (f : L → L') :
    (Open.mapBranes (K := K) (d := d) f).IsHSplit := fun X Y => by
  let e := BoundaryIso.unionMapBranes f X.obj.boundary Y.obj.boundary
  let A : ZeroCycleCategory (Open K d L') :=
    ⟨tensorObj (R := K) ((Open.mapBranes f).obj X) ((Open.mapBranes f).obj Y)⟩
  let B : ZeroCycleCategory (Open K d L') := ⟨(Open.mapBranes f).obj (tensorObj (R := K) X Y)⟩
  let φ : A ⟶ B := ⟨(Open.mapBranes f).μ X Y, (Open.mapBranes f).μ_mem X Y⟩
  let ψ : B ⟶ A := ⟨ObjectProperty.homMk (surfaceRelabel K d e.symm), surfaceRelabel_mem _,
    InducedCategory.hom_ext (boundaryChain_surfaceRelabel _)⟩
  have h₁ : glueChain K d _ _ _ (surfaceRelabel K d e) (surfaceRelabel K d e.symm) =
      surfaceId K d _ := by
    rw [glueChain_surfaceRelabel, BoundaryIso.self_trans_symm, surfaceRelabel_refl]
  have h₂ : glueChain K d _ _ _ (surfaceRelabel K d e.symm) (surfaceRelabel K d e) =
      surfaceId K d _ := by
    rw [glueChain_surfaceRelabel, BoundaryIso.symm_trans_self, surfaceRelabel_refl]
  have : IsIso φ :=
    ⟨ψ, WideSubcategory.hom_ext _ (InducedCategory.hom_ext h₁),
      WideSubcategory.hom_ext _ (InducedCategory.hom_ext h₂)⟩
  show IsIso ((CategoryTheory.Quotient.functor (zeroBoundaryRel (Open K d L'))).map φ)
  infer_instance

/-- The functor of a composite map of branes is the composite of the functors. -/
theorem Open.mapBranes_map_map {L'' : Type u} (f : L → L') (g : L' → L'') {X Y : Open K d L}
    (x : X ⟶ Y) :
    (Open.mapBranes g).map ((Open.mapBranes f).map x) = (Open.mapBranes (g ∘ f)).map x :=
  InducedCategory.hom_ext (mapChains_mapChains f g x.hom)

/-- The functor of the identity changes no morphism. -/
theorem Open.mapBranes_id_map {X Y : Open K d L} (x : X ⟶ Y) :
    (Open.mapBranes (id : L → L)).map x = x :=
  InducedCategory.hom_ext (mapChains_id x.hom)

/-- The comparison maps compose. -/
theorem Open.mapBranes_μ_comp {L'' : Type u} (f : L → L') (g : L' → L'') (X Y : Open K d L) :
    (Open.mapBranes g).μ ((Open.mapBranes f).obj X) ((Open.mapBranes f).obj Y) ≫
        (Open.mapBranes g).map ((Open.mapBranes f).μ X Y) =
      (Open.mapBranes (g ∘ f)).μ X Y :=
  InducedCategory.hom_ext
    (surfaceRelabel_unionMapBranes_comp f g X.obj.boundary Y.obj.boundary)

/-- The comparison maps of the identity of branes are identities. -/
theorem Open.mapBranes_id_μ (X Y : Open K d L) :
    (Open.mapBranes (id : L → L)).μ X Y = 𝟙 (tensorObj (R := K) X Y) :=
  InducedCategory.hom_ext <| by
    show surfaceRelabel K d _ = surfaceId K d _
    rw [← surfaceRelabel_refl]
    exact congrArg _ (BoundaryIso.ext_apply (fun _ => rfl) fun _ => rfl)

end Functors

variable (K : Type u) [Field K] [CharZero K] (d : ℤ)

/-- An open TCFT of dimension `d`: a set of branes `Λ` with an h-split symmetric monoidal dg
functor from `O^d_Λ` to complexes over `K`.

See more: costello-tcft-calabi-yau p.27
See more: costello-tcft-calabi-yau p.27
Convention: `O^d_Λ` is the cellular model `Open` of p. 34; nothing is asked at the empty boundary type (p. 21). -/
structure OpenTCFTOverBranes : Type (u + 1) where
  /-- The set of branes. -/
  branes : Type u
  /-- The theory on it. -/
  theory : OpenTCFT K d branes

variable {K d}

/-- A morphism of open TCFTs `(Λ, Φ) → (Λ', Φ')`: a map `f : Λ → Λ'` and a morphism from `Φ` to
the restriction of `Φ'` along `f_*`.

See more: costello-tcft-calabi-yau p.27
See more: costello-tcft-calabi-yau p.27 -/
@[ext] structure OpenTCFTOverBranes.Hom (Φ Ψ : OpenTCFTOverBranes K d) where
  /-- The map of branes. -/
  map : Φ.branes → Ψ.branes
  /-- The morphism of modules. -/
  hom : Φ.theory.obj ⟶ (restrict (Open.mapBranes map)).obj Ψ.theory.obj

/-- Open TCFTs over all sets of branes form a category: maps of branes compose, and the morphisms
of modules compose after restriction. -/
instance : Category (OpenTCFTOverBranes K d) where
  Hom := OpenTCFTOverBranes.Hom
  id Φ :=
    { map := id
      hom :=
        { app := fun _ => LinearMap.id
          app_mem := fun h => h
          d_app := fun _ => rfl
          app_act := fun x m => by
            show Φ.theory.obj.act x m = Φ.theory.obj.act ((Open.mapBranes id).map x) m
            rw [Open.mapBranes_id_map]
            rfl
          app_μ := fun {X Y} m m' => by
            show Φ.theory.obj.μ X Y (m ⊗ₜ m') =
              Φ.theory.obj.act ((Open.mapBranes id).μ X Y) (Φ.theory.obj.μ X Y (m ⊗ₜ m'))
            rw [Open.mapBranes_id_μ]
            exact (Φ.theory.obj.act_id _).symm } }
  comp {Φ Ψ Θ} φ ψ :=
    { map := ψ.map ∘ φ.map
      hom :=
        { app := fun X => (LeftModule.Hom.app ψ.hom ((Open.mapBranes φ.map).obj X)).comp
            (LeftModule.Hom.app φ.hom X)
          app_mem := fun h => LeftModule.Hom.app_mem ψ.hom (LeftModule.Hom.app_mem φ.hom h)
          d_app := fun {X} m => (congrArg (LeftModule.Hom.app ψ.hom _)
            (LeftModule.Hom.d_app φ.hom m)).trans (LeftModule.Hom.d_app ψ.hom _)
          app_act := fun x m => by
            refine (congrArg (LeftModule.Hom.app ψ.hom _)
              (LeftModule.Hom.app_act φ.hom x m)).trans ?_
            refine (LeftModule.Hom.app_act ψ.hom ((Open.mapBranes φ.map).map x) _).trans ?_
            show Θ.theory.obj.act ((Open.mapBranes ψ.map).map ((Open.mapBranes φ.map).map x)) _ = _
            rw [Open.mapBranes_map_map]
            rfl
          app_μ := fun {X Y} m m' => by
            refine (congrArg (LeftModule.Hom.app ψ.hom _)
              (LeftModule.Hom.app_μ φ.hom m m')).trans ?_
            refine (LeftModule.Hom.app_act ψ.hom ((Open.mapBranes φ.map).μ X Y) _).trans ?_
            refine (congrArg _ (LeftModule.Hom.app_μ ψ.hom _ _)).trans ?_
            exact (Θ.theory.obj.act_comp _ _ _).symm.trans (congrArg (fun u => Θ.theory.obj.act u _)
              (Open.mapBranes_μ_comp φ.map ψ.map X Y)) } }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end ChainFactorization

end
