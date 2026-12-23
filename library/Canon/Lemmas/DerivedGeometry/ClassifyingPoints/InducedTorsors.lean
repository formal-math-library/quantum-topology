import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors
import Canon.Lemmas.MainEquivalence.DeepBundles.InducedTorsor

/-!
# Induced torsors

A homomorphism `G' ⟶ G` of affine algebraic groups over a field, given on functions by `π`, takes a
torsor `P` of `G'` to the induced torsor `P ×^G' G` of `G`, the target of the universal map out of
`P` that is equivariant along it.  It is functorial in `P`, and for the trivial torsor it is the
trivial torsor, on whose automorphisms the homomorphism acts.

## Main definitions

* `DerivedGeometry.inducedTorsor π P`: the induced torsor, with the map `toInducedTorsor π P`.
* `DerivedGeometry.torsorInduction π`: the morphism of the prestacks of torsors.
* `DerivedGeometry.toInducedTorsors`: a natural equivariant map factors through it.
* `DerivedGeometry.classifyingInducedTorsors π`: on trivial torsors it is the homomorphism.
-/

noncomputable section

universe u v w

open CategoryTheory HopfAlgebra HopfAlgebra.AffineTorsor LanglandsSpectral

namespace DerivedGeometry

/-- Transformations of maps to a prestack in groupoids are invertible. -/
theorem ClassicalPrestack.isIso_toNatTrans_app {k : Type u} [CommRing k]
    {X : BasedCategory.{v, w} (CommAlgCat.{u} k)} {Y : ClassicalPrestack k}
    {F G : X ⥤ᵇ Y.toBasedCategory} (α : F ⟶ G) (a : X.obj) : IsIso (α.toNatTrans.app a) := by
  have := Y.isStronglyCocartesian (α.toNatTrans.app a)
  have := α.isHomLift' a
  have : IsIso (Y.p.map (α.toNatTrans.app a)) := by
    rw [IsHomLift.fac' Y.p (𝟙 (X.p.obj a)) (α.toNatTrans.app a)]
    infer_instance
  exact Functor.IsStronglyCocartesian.isIso_of_base_isIso Y.p (Y.p.map (α.toNatTrans.app a)) _

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H →ₐc[k] H') {B C : Type u} [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C]

/-- The homomorphism as a map of the groups, torsors over the ground field. -/
def unitAlong : HomAlong π (AlgHom.id k k) (unit k H) (unit k H') where
  toAlgHom := π
  coact_apply a := (CoalgHomClass.map_comp_comul_apply π a).symm
  map_algebraMap c := (π : H →ₐ[k] H').commutes c

/-- A trivialisation after the homomorphism. -/
def trivialisationAlong {V : AffineTorsor k H' C} (v : Hom (Algebra.ofId k C) (unit k H') V) :
    HomAlong π (Algebra.ofId k C) (unit k H) V :=
  (unitAlong π).homComp v fun _ ↦ rfl

/-- The homomorphism as a map of trivial torsors. -/
def trivialAlong (B : Type u) [CommRing B] [Algebra k B] :
    HomAlong π (AlgHom.id k B) (trivial k H B) (trivial k H' B) :=
  (HomAlong.existsUnique_extend (trivialisation k H B) (χ := AlgHom.id k B)
    (χ' := Algebra.ofId k B) (fun _ ↦ rfl)
    (trivialisationAlong π (trivialisation k H' B))).choose

/-- It carries the trivialisation to the trivialisation. -/
theorem trivialAlong_comp_trivialisation (B : Type u) [CommRing B] [Algebra k B] :
    (trivialAlong π B).toAlgHom.comp (trivialisation k H B).toAlgHom =
      (trivialisation k H' B).toAlgHom.comp (π : H →ₐ[k] H') :=
  (HomAlong.existsUnique_extend (trivialisation k H B) (χ := AlgHom.id k B)
    (χ' := Algebra.ofId k B) (fun _ ↦ rfl)
    (trivialisationAlong π (trivialisation k H' B))).choose_spec.1

/-- Translations go through the homomorphism. -/
theorem comp_translateLeft (B : CommAlgCat.{u} k) {T : AffineTorsor k H B}
    {U : AffineTorsor k H' B} (r : HomAlong π (AlgHom.id k B) T U)
    {φ : Hom (Algebra.ofId k B) (unit k H) T} {ψ : Hom (Algebra.ofId k B) (unit k H') U}
    (h : r.toAlgHom.comp φ.toAlgHom = ψ.toAlgHom.comp (π : H →ₐ[k] H')) (g : Points k H' B) :
    r.toAlgHom.comp (translateLeft (pointsPrecomp π B g) φ).toAlgHom =
      (translateLeft g ψ).toAlgHom.comp (π : H →ₐ[k] H') := by
  have hb : (r.toAlgHom.comp T.baseMap) = U.baseMap := AlgHom.ext r.map_algebraMap
  have e : HopfAlgebra.pointsMap k H r.toAlgHom
      (homPoint (translateLeft (pointsPrecomp π B g) φ)) =
        pointsPrecomp π (.of k U.A) (homPoint (translateLeft g ψ)) := by
    rw [homPoint_translateLeft, homPoint_translateLeft, map_mul, map_mul, pointsMap_pointsMap_apply,
      hb]
    exact congrArg₂ (· * ·) rfl (Units.ext (WithConv.ofConv_injective h))
  exact congrArg (fun u : Points k H U.A ↦ (u : WithConv (H →ₐ[k] U.A)).ofConv) e

/-- The maps of trivial torsors are natural. -/
theorem trivialAlong_comp {C : CommAlgCat.{u} k} {χ : B →ₐ[k] C}
    {e : Hom χ (trivial k H B) (trivial k H C)} {e' : Hom χ (trivial k H' B) (trivial k H' C)}
    {g : Points k H' C} (he : e.mapTrivialisation (trivialisation k H B) =
      translateLeft (pointsPrecomp π C g) (trivialisation k H C))
    (he' : e'.mapTrivialisation (trivialisation k H' B) =
      translateLeft g (trivialisation k H' C)) :
    (trivialAlong π C).toAlgHom.comp e.toAlgHom =
      e'.toAlgHom.comp (trivialAlong π B).toAlgHom := by
  refine algHom_ext_of_hom (trivialisation k H B) (fun b ↦ ?_) ?_
  · simp only [AlgHom.comp_apply, Hom.map_algebraMap, HomAlong.map_algebraMap, AlgHom.id_apply]
  · rw [AlgHom.comp_assoc, AlgHom.comp_assoc, trivialAlong_comp_trivialisation]
    exact (congrArg (trivialAlong π C).toAlgHom.comp (congrArg Hom.toAlgHom he)).trans
      ((comp_translateLeft π C _ (trivialAlong_comp_trivialisation π C) g).trans
        (congrArg (AlgHom.comp · (π : H →ₐ[k] H')) (congrArg Hom.toAlgHom he')).symm)

variable [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k H']

/-- The torsor induced along a homomorphism. -/
def inducedTorsor (U : AffineTorsor k H' B) : AffineTorsor k H B :=
  (exists_homAlong π U).choose

/-- The equivariant map from a torsor to the induced one. -/
def toInducedTorsor (U : AffineTorsor k H' B) :
    HomAlong π (AlgHom.id k B) (inducedTorsor π U) U :=
  (exists_homAlong π U).choose_spec.some

variable {π}

/-- An equivariant map out of a torsor factors through the induced torsor. -/
def fromInducedTorsor {χ : B →ₐ[k] C} {T : AffineTorsor k H B} {V : AffineTorsor k H' C}
    (g : HomAlong π χ T V) : Hom χ T (inducedTorsor π V) :=
  ((toInducedTorsor π V).existsUnique_comp_eq g).choose

/-- The factorisation. -/
theorem toInducedTorsor_comp_from {χ : B →ₐ[k] C} {T : AffineTorsor k H B}
    {V : AffineTorsor k H' C} (g : HomAlong π χ T V) :
    (toInducedTorsor π V).toAlgHom.comp (fromInducedTorsor g).toAlgHom = g.toAlgHom :=
  ((toInducedTorsor π V).existsUnique_comp_eq g).choose_spec.1

/-- Maps of torsors from an induced torsor are determined after the equivariant map. -/
theorem hom_inducedTorsor_ext {χ : B →ₐ[k] C} {T : AffineTorsor k H B} {V : AffineTorsor k H' C}
    {e e' : Hom χ T (inducedTorsor π V)}
    (h : (toInducedTorsor π V).toAlgHom.comp e.toAlgHom =
      (toInducedTorsor π V).toAlgHom.comp e'.toAlgHom) : e = e' :=
  ((toInducedTorsor π V).existsUnique_comp_eq
    ((toInducedTorsor π V).compHom e' fun _ ↦ rfl)).unique h rfl

variable (π)

/-- The map of induced torsors of a map of torsors. -/
def inducedTorsorMap {χ : B →ₐ[k] C} {U : AffineTorsor k H' B} {V : AffineTorsor k H' C}
    (e : Hom χ U V) : Hom χ (inducedTorsor π U) (inducedTorsor π V) :=
  fromInducedTorsor ((toInducedTorsor π U).homComp e (χ := χ) fun _ ↦ (rfl : χ _ = χ _))

/-- It is compatible with the equivariant maps. -/
theorem toInducedTorsor_comp_map {χ : B →ₐ[k] C} {U : AffineTorsor k H' B}
    {V : AffineTorsor k H' C} (e : Hom χ U V) :
    (toInducedTorsor π V).toAlgHom.comp (inducedTorsorMap π e).toAlgHom =
      e.toAlgHom.comp (toInducedTorsor π U).toAlgHom :=
  toInducedTorsor_comp_from _

/-- Maps into an induced torsor that agree after the equivariant map form a commutative square. -/
theorem comp_eq_map_comp {B' C' : Type u} [CommRing B'] [Algebra k B'] [CommRing C'] [Algebra k C']
    {ψ : B →ₐ[k] B'} {ψ' : C →ₐ[k] C'} {χ : B →ₐ[k] C} {χ' : B' →ₐ[k] C'} {φ : B →ₐ[k] C'}
    (h : ∀ b, φ b = χ' (ψ b)) (h' : ∀ b, φ b = ψ' (χ b)) {S : AffineTorsor k H B}
    {T : AffineTorsor k H B'} {U : AffineTorsor k H' C} {V : AffineTorsor k H' C'}
    (e : Hom ψ S T) (f : Hom ψ' U V) (g : HomAlong π χ S U) (g' : HomAlong π χ' T V)
    (w : g'.toAlgHom.comp e.toAlgHom = f.toAlgHom.comp g.toAlgHom) :
    (fromInducedTorsor g').comp e h = (inducedTorsorMap π f).comp (fromInducedTorsor g) h' := by
  refine hom_inducedTorsor_ext ?_
  rw [Hom.comp_toAlgHom, Hom.comp_toAlgHom, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
    toInducedTorsor_comp_from, toInducedTorsor_comp_map, AlgHom.comp_assoc,
    toInducedTorsor_comp_from]
  exact w

/-- The maps of induced torsors compose. -/
theorem inducedTorsorMap_comp {D : Type u} [CommRing D] [Algebra k D] {χ : B →ₐ[k] C}
    {χ' : C →ₐ[k] D} {φ : B →ₐ[k] D} (h : ∀ b, φ b = χ' (χ b)) {U : AffineTorsor k H' B}
    {V : AffineTorsor k H' C} {W : AffineTorsor k H' D} (e : Hom χ U V) (f : Hom χ' V W) :
    inducedTorsorMap π (f.comp e h) = (inducedTorsorMap π f).comp (inducedTorsorMap π e) h := by
  refine hom_inducedTorsor_ext ?_
  rw [Hom.comp_toAlgHom, ← AlgHom.comp_assoc, toInducedTorsor_comp_map, toInducedTorsor_comp_map,
    AlgHom.comp_assoc, toInducedTorsor_comp_map, Hom.comp_toAlgHom, AlgHom.comp_assoc]

/-- The torsor induced by a locally trivial torsor is locally trivial. -/
theorem isLocallyTrivial_inducedTorsor {U : AffineTorsor k H' B} (hU : U.IsLocallyTrivial) :
    (inducedTorsor π U).IsLocallyTrivial := by
  obtain ⟨S, _, _, f, hf₁, hf₂, V, ⟨u⟩, ⟨v⟩⟩ := hU
  exact ⟨S, _, _, f, hf₁, hf₂, inducedTorsor π V, ⟨inducedTorsorMap π u⟩,
    ⟨fromInducedTorsor (trivialisationAlong π v)⟩⟩

/-- The induced torsor as a functor. -/
def inducedTorsorFunctor : LocallyTrivialTorsor k H' ⥤ LocallyTrivialTorsor k H where
  obj a := ⟨a.base, inducedTorsor π a.torsor, isLocallyTrivial_inducedTorsor π a.isLocallyTrivial⟩
  map m := ⟨m.base, inducedTorsorMap π m.map⟩
  map_id a := LocallyTrivialTorsor.Hom.ext rfl (congrArg Hom.toAlgHom
    (hom_inducedTorsor_ext (e' := Hom.id _) (toInducedTorsor_comp_map π (Hom.id a.torsor))))
  map_comp m n := LocallyTrivialTorsor.Hom.ext rfl (congrArg Hom.toAlgHom
    (inducedTorsorMap_comp π (fun _ ↦ rfl) m.map n.map))

/-- **Induced torsors**, as a morphism of the prestacks of locally trivial torsors. -/
def torsorInduction : (ClassicalPrestack.torsors k H').toBasedCategory ⥤ᵇ
    (ClassicalPrestack.torsors k H).toBasedCategory where
  toFunctor := inducedTorsorFunctor π
  w := rfl

variable {π}

/-- **A natural equivariant map out of torsors factors through the induced ones.** -/
def toInducedTorsors {D : Type v} [Category.{w} D] {F : D ⥤ LocallyTrivialTorsor k H'}
    {G : D ⥤ LocallyTrivialTorsor k H} (β : ∀ d, (G.obj d).base ⟶ (F.obj d).base)
    (g : ∀ d, HomAlong π (β d).hom (G.obj d).torsor (F.obj d).torsor)
    (hβ : ∀ {d d'} (m : d ⟶ d'), (G.map m).base ≫ β d' = β d ≫ (F.map m).base)
    (hg : ∀ {d d'} (m : d ⟶ d'), (g d').toAlgHom.comp (G.map m).map.toAlgHom =
      (F.map m).map.toAlgHom.comp (g d).toAlgHom) : G ⟶ F ⋙ inducedTorsorFunctor π where
  app d := ⟨β d, fromInducedTorsor (g d)⟩
  naturality _ d' m := LocallyTrivialTorsor.Hom.ext (hβ m) (congrArg Hom.toAlgHom
    (comp_eq_map_comp π (φ := ((G.map m).base ≫ β d').hom) (fun _ ↦ rfl)
      (fun b ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (hβ m)) b)
      (G.map m).map (F.map m).map (g _) (g _) (hg m)))

variable (π) in
/-- **The torsors induced by trivial torsors are trivial**, and their automorphisms the images under
the homomorphism. -/
def classifyingInducedTorsors :
    (classifyingFunctor π).comp (classifyingToTorsors k H) ⟶
      (classifyingToTorsors k H').comp (torsorInduction π) where
  toNatTrans := toInducedTorsors (F := torsorClassifyingFunctor k H')
    (G := (classifyingFunctor π).toFunctor ⋙ torsorClassifyingFunctor k H)
    (fun a ↦ 𝟙 a.base) (fun a ↦ trivialAlong π a.base) (fun _ ↦ rfl) fun {_ b} m ↦
      trivialAlong_comp π ((classifyingTrivialMap_spec k H ((classifyingFunctor π).map m)).trans
        (congrArg (translateLeft · (trivialisation k H b.base))
          (map_inv (pointsPrecomp π b.base) m.elem).symm)) (classifyingTrivialMap_spec k H' m)
  isHomLift' a := IsHomLift.map (LocallyTrivialTorsor.forget k H)
    (show (⟨a.base, _, _⟩ : LocallyTrivialTorsor k H) ⟶ ⟨a.base, _, _⟩ from
      ⟨𝟙 a.base, fromInducedTorsor (trivialAlong π a.base)⟩)

end DerivedGeometry
