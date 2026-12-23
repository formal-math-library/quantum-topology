import Canon.DerivedGeometry.ArtinStack
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.IdentityPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelSmooth
import Canon.Lemmas.RingTheory.SmoothCoverDescent

/-!
# Finiteness of the affines smooth over a prestack

Noetherian components and finitely generated homotopy groups pass to the targets of smooth maps
of animated algebras and descend along jointly surjective families of them.  So they hold at
every affine smooth over a prestack as soon as they hold at the members of a smooth atlas.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 4.4.

## Main results

* `DerivedGeometry.animatedAlgebras.IsSmooth.noetherian_finite_target`
* `DerivedGeometry.animatedAlgebras.noetherian_finite_of_smooth_cover`
* `DerivedGeometry.Prestack.exists_smooth_cover_of_isSmoothPoint`
* `DerivedGeometry.Prestack.noetherian_finite_of_isSmoothPoint`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.NerveEdge

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map through a map that a second one starts with starts with the second. -/
theorem exists_eq_comp {C : Type*} [Category C] {Y Y' W Z Z' : C} {p : Y ⟶ Y'} {b : Y' ⟶ W}
    {l : W ⟶ Z} {a : Y' ⟶ Z} {r : Z ⟶ Z'} {e : Y ⟶ Z'} {s : Y ⟶ W} (hs : s = p ≫ b)
    (hl : b ≫ l = a) (he : e = p ≫ a ≫ r) : ∃ t, e = s ≫ t :=
  ⟨l ≫ r, by subst hs hl he; simp only [Category.assoc]⟩

/-- Edges out of a strongly initial vertex are sent to composable maps by the composite of a map
with a map to the nerve of a category. -/
theorem hom_map_map_comp {C : Type (u + 1)} [Category.{u} C] {X Y : SSet.{u + 1}} (F : X ⟶ Y)
    (G : Y ⟶ nerve C) {x y z : X _⦋0⦌} (hx : IsStronglyInitial x) (a : Edge x y) (b : Edge y z)
    (c : Edge x z) : hom ((a.map F).map G) ≫ hom ((b.map F).map G) = hom ((c.map F).map G) :=
  hx.hom_map_comp (F ≫ G) a b c

/-- A transport of algebras is bijective. -/
theorem bijective_eqToHom {A B : CommAlgCat.{u} k} (h : A = B) :
    Function.Bijective (eqToHom h).hom.toRingHom := by
  subst h
  exact Function.bijective_id

namespace animatedAlgebras

/-- Equal diagrams with equal maps between them have isomorphic values, by a transport on the
first diagram. -/
theorem exists_iso_app_of_heq {J J' E : Type*} [Category J] [Category J'] [Category E]
    {C' S' : J' ⥤ E} {C S : J ⥤ E} {θ : J' ⥤ J} (hC : C' = θ ⋙ C) (hS : S' = θ ⋙ S)
    {c' : C' ⟶ S'} {e' : S' ⟶ C'} {c : C ⟶ S} {e : S ⟶ C}
    (hc : c' ≍ Functor.whiskerLeft θ c) (he : e' ≍ Functor.whiskerLeft θ e) (l : J') {j : J}
    (hj : θ.obj l = j) (h : C'.obj l = C.obj j) :
    ∃ b : S'.obj l ≅ S.obj j,
      c'.app l ≫ b.hom = eqToHom h ≫ c.app j ∧ e'.app l ≫ eqToHom h = b.hom ≫ e.app j := by
  subst hC hS hj
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq he
  exact ⟨Iso.refl _, by simp⟩

variable {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (σ : (animatedAlgebras k).obj m)
  (l : Fin (m'.unop.len + 1)) {j : Fin (m.unop.len + 1)} (hj : θ.unop.toOrderHom l = j)

include hj in
/-- The components at a vertex of a face are those of the simplex. -/
theorem piZeroChain_map_obj :
    (piZeroChain ((animatedAlgebras k).map θ σ)).obj l = (piZeroChain σ).obj j := by
  obtain ⟨a, -⟩ : ∃ h : piZeroChain ((animatedAlgebras k).map θ σ) =
      θ.unop.toOrderHom.monotone.functor ⋙ piZeroChain σ, True :=
    ⟨congrArg (· ⋙ AlgebraPresheaf.toAlgebra k) (modelChain_map _ θ σ), trivial⟩
  rw [← hj, a]
  rfl

-- Matching the chains of algebras of a face with those of the simplex is slow.
set_option maxHeartbeats 800000 in
include hj in
/-- The homotopy group at a vertex of a face is that of the simplex, semilinearly over a transport
of the components. -/
theorem exists_bijective_homotopyGroup_map (n : ℕ)
    (h : (piZeroChain ((animatedAlgebras k).map θ σ)).obj l = (piZeroChain σ).obj j) :
    ∃ g : homotopyGroup n ((animatedAlgebras k).map θ σ) l →ₛₗ[(eqToHom h).hom.toRingHom]
      homotopyGroup n σ j, Function.Bijective g := by
  obtain ⟨b, hc, he⟩ := exists_iso_app_of_heq (θ := θ.unop.toOrderHom.monotone.functor)
    (C' := piZeroChain ((animatedAlgebras k).map θ σ))
    (S' := sphereClasses n ((animatedAlgebras k).map θ σ))
    (C := piZeroChain σ) (S := sphereClasses n σ)
    (c' := sphereConstants n ((animatedAlgebras k).map θ σ))
    (e' := sphereEvaluation n ((animatedAlgebras k).map θ σ))
    (c := sphereConstants n σ) (e := sphereEvaluation n σ)
    (congrArg (· ⋙ AlgebraPresheaf.toAlgebra k) (modelChain_map _ θ σ))
    (congrArg (· ⋙ AlgebraPresheaf.toAlgebra k) (modelChain_map _ θ σ))
    (invariantAlgebraHom_map _ _ _ θ σ) (invariantAlgebraHom_map _ _ _ θ σ) l hj h
  let a := eqToHom h
  refine ⟨
    { toFun := fun x => ⟨b.hom.hom x.1, RingHom.mem_ker.2 <|
        (congrArg (·.hom x.1) he).symm.trans
          ((congrArg a.hom (RingHom.mem_ker.1 x.2)).trans (map_zero _))⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun r x => Subtype.ext ((map_mul _ _ _).trans
        (congrArg (· * _) (congrArg (·.hom r) hc))) },
    fun x y hxy => Subtype.ext ((ConcreteCategory.bijective_of_isIso b.hom).1
      (congrArg Subtype.val hxy)), fun y => ?_⟩
  obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso b.hom).2 y.1
  refine ⟨⟨x, RingHom.mem_ker.2 ((ConcreteCategory.bijective_of_isIso a).1 ?_)⟩, Subtype.ext hx⟩
  exact ((congrArg (·.hom x) he).trans ((congrArg _ hx).trans (RingHom.mem_ker.1 y.2))).trans
    (map_zero a.hom).symm

include hj in
/-- Noetherian components and finite homotopy groups at a vertex of a face are those at the
vertex of the simplex. -/
theorem noetherian_finite_map_iff :
    (IsNoetherianRing ((piZeroChain ((animatedAlgebras k).map θ σ)).obj l) ∧
        ∀ n, Module.Finite ((piZeroChain ((animatedAlgebras k).map θ σ)).obj l)
          (homotopyGroup n ((animatedAlgebras k).map θ σ) l)) ↔
      IsNoetherianRing ((piZeroChain σ).obj j) ∧
        ∀ n, Module.Finite ((piZeroChain σ).obj j) (homotopyGroup n σ j) := by
  let h := piZeroChain_map_obj θ σ l hj
  let c := (CommAlgCat.algEquivOfIso (eqToIso h)).toRingEquiv
  have : RingHomSurjective (eqToHom h).hom.toRingHom :=
    ⟨(bijective_eqToHom h).2⟩
  refine and_congr ⟨fun _ => isNoetherianRing_of_ringEquiv _ c,
    fun _ => isNoetherianRing_of_ringEquiv _ c.symm⟩ (forall_congr' fun n => ?_)
  obtain ⟨g, hg⟩ := exists_bijective_homotopyGroup_map θ σ l hj n h
  exact LinearMap.finite_iff_of_bijective g hg

/-- Along a face, a base change of homotopy groups starts at the vertex of the face. -/
theorem exists_isSemilinearBaseChange_map (n : ℕ) {v : (animatedAlgebras k).obj m'}
    (hv : (animatedAlgebras k).map θ σ = v) (l : Fin (m'.unop.len + 1))
    {j j' : Fin (m.unop.len + 1)} (hj : θ.unop.toOrderHom l = j) (hjj : j ≤ j')
    (h : (piZeroChain v).obj l = (piZeroChain σ).obj j)
    (hf : (homotopyGroupMap n σ hjj).IsSemilinearBaseChange) :
    ∃ g : homotopyGroup n v l
        →ₛₗ[((piZeroChain σ).map (homOfLE hjj)).hom.toRingHom.comp (eqToHom h).hom.toRingHom]
      homotopyGroup n σ j', g.IsSemilinearBaseChange := by
  subst hv
  obtain ⟨g, hg⟩ := exists_bijective_homotopyGroup_map θ σ l hj n h
  have : RingHomCompTriple (eqToHom h).hom.toRingHom
      ((piZeroChain σ).map (homOfLE hjj)).hom.toRingHom
      (((piZeroChain σ).map (homOfLE hjj)).hom.toRingHom.comp (eqToHom h).hom.toRingHom) := ⟨rfl⟩
  exact ⟨_, (LinearMap.IsSemilinearBaseChange.of_bijective (g := g) (bijective_eqToHom h)
    hg).comp hf
    (χ := ((piZeroChain σ).map (homOfLE hjj)).hom.toRingHom.comp (eqToHom h).hom.toRingHom)⟩

/-- A smooth cover read on the homotopy groups of a family of simplices with one face. -/
theorem noetherian_finite_of_faces {ι : Type*} {v : (animatedAlgebras k).obj m'}
    (l : Fin (m'.unop.len + 1)) {j j' : Fin (m.unop.len + 1)} (hj : θ.unop.toOrderHom l = j)
    (hjj : j ≤ j') (ρ : ι → (animatedAlgebras k).obj m)
    (hρ : ∀ i, (animatedAlgebras k).map θ (ρ i) = v)
    (hs : ∀ i, ((piZeroChain (ρ i)).map (homOfLE hjj)).hom.toRingHom.Smooth)
    (hbc : ∀ i n, (homotopyGroupMap n (ρ i) hjj).IsSemilinearBaseChange)
    (h : ∀ i, (piZeroChain v).obj l = (piZeroChain (ρ i)).obj j)
    (hsurj : ∀ p : PrimeSpectrum ((piZeroChain v).obj l), ∃ i, p ∈ Set.range (PrimeSpectrum.comap
      (((piZeroChain (ρ i)).map (homOfLE hjj)).hom.toRingHom.comp (eqToHom (h i)).hom.toRingHom)))
    (hN : ∀ i, IsNoetherianRing ((piZeroChain (ρ i)).obj j') ∧
      ∀ n, Module.Finite ((piZeroChain (ρ i)).obj j') (homotopyGroup n (ρ i) j')) :
    IsNoetherianRing ((piZeroChain v).obj l) ∧
      ∀ n, Module.Finite ((piZeroChain v).obj l) (homotopyGroup n v l) := by
  have hF (i : ι) : (((piZeroChain (ρ i)).map (homOfLE hjj)).hom.toRingHom.comp
      (eqToHom (h i)).hom.toRingHom).Smooth :=
    RingHom.Smooth.respectsIso.2 _ (CommAlgCat.algEquivOfIso (eqToIso (h i))).toRingEquiv (hs i)
  have (i : ι) : IsNoetherianRing ((piZeroChain (ρ i)).obj j') := (hN i).1
  refine ⟨RingHom.isNoetherianRing_of_smooth_cover hF hsurj, fun n => ?_⟩
  have (i : ι) : Module.Finite ((piZeroChain (ρ i)).obj j') (homotopyGroup n (ρ i) j') :=
    (hN i).2 n
  choose g hg using fun i =>
    exists_isSemilinearBaseChange_map θ (ρ i) n (hρ i) l hj hjj (h i) (hbc i n)
  exact RingHom.finite_of_smooth_cover hF hsurj hg

/-- The components at the source of an edge are those of the edge at its first vertex. -/
theorem piZeroChain_source {x z : (animatedAlgebras k) _⦋0⦌} (s : Edge x z) :
    (piZeroChain x).obj (0 : Fin 1) = (piZeroChain s.edge).obj (0 : Fin 2) := by
  suffices H : ∀ v, (animatedAlgebras k).map (SimplexCategory.δ 1).op s.edge = v →
      (piZeroChain v).obj (0 : Fin 1) = (piZeroChain s.edge).obj (0 : Fin 2) from H x s.src_eq
  rintro _ rfl
  exact piZeroChain_map_obj (SimplexCategory.δ 1).op s.edge (0 : Fin 1) (j := (0 : Fin 2)) rfl

variable {e : (animatedAlgebras k) _⦋1⦌}

/-- **Noetherian components and finite homotopy groups ascend along smooth maps.** -/
theorem IsSmooth.noetherian_finite_target (he : IsSmooth e) {x z : (animatedAlgebras k) _⦋0⦌}
    (hx : (animatedAlgebras k).δ 1 e = x) (hz : (animatedAlgebras k).δ 0 e = z)
    (h : IsNoetherianRing ((piZeroChain x).obj (0 : Fin 1)) ∧
      ∀ n, Module.Finite ((piZeroChain x).obj (0 : Fin 1)) (homotopyGroup n x (0 : Fin 1))) :
    IsNoetherianRing ((piZeroChain z).obj (0 : Fin 1)) ∧
      ∀ n, Module.Finite ((piZeroChain z).obj (0 : Fin 1)) (homotopyGroup n z (0 : Fin 1)) := by
  subst hx hz
  obtain ⟨hR, hM⟩ := (noetherian_finite_map_iff (SimplexCategory.δ 1).op e (0 : Fin 1)
    (j := (0 : Fin 2)) rfl).1 h
  refine (noetherian_finite_map_iff (SimplexCategory.δ 0).op e (0 : Fin 1)
    (j := (1 : Fin 2)) rfl).2 ?_
  change IsNoetherianRing ((piZeroChain e).obj (1 : Fin 2)) ∧
    ∀ n, Module.Finite ((piZeroChain e).obj (1 : Fin 2)) (homotopyGroup n e (1 : Fin 2))
  have : IsNoetherianRing ((piZeroChain e).obj (0 : Fin 2)) := hR
  let := (piZeroMap e).toAlgebra
  have : Algebra.Smooth ((piZeroChain e).obj (0 : Fin 2)) ((piZeroChain e).obj (1 : Fin 2)) := he.2
  refine ⟨Algebra.FiniteType.isNoetherianRing ((piZeroChain e).obj (0 : Fin 2)) _, fun n => ?_⟩
  have : Module.Finite ((piZeroChain e).obj (0 : Fin 2)) (homotopyGroup n e (0 : Fin 2)) := hM n
  let := Module.compHom (homotopyGroup n e (1 : Fin 2)) (piZeroMap e)
  have : IsScalarTower ((piZeroChain e).obj (0 : Fin 2)) ((piZeroChain e).obj (1 : Fin 2))
      (homotopyGroup n e (1 : Fin 2)) := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.Finite.equiv (IsBaseChange.equiv (he.1.2 n))

/-- The map of components of an edge, read from a vertex equal to its source. -/
theorem hom_map_piZero {x z : (animatedAlgebras k) _⦋0⦌} (s : Edge x z) :
    ∃ (h₁ : (piZeroChain x).obj (0 : Fin 1) = (piZeroChain s.edge).obj (0 : Fin 2))
      (h₂ : (piZeroChain s.edge).obj (1 : Fin 2) = (piZeroChain z).obj (0 : Fin 1)),
      hom (s.map (piZero k)) = eqToHom h₁ ≫
        (piZeroChain s.edge).map (homOfLE (Fin.zero_le (1 : Fin 2))) ≫ eqToHom h₂ :=
  ⟨_, _, rfl⟩

/-- **Noetherian components and finite homotopy groups descend along smooth covers.** -/
theorem noetherian_finite_of_smooth_cover {ι : Type*} {x : (animatedAlgebras k) _⦋0⦌}
    {z : ι → (animatedAlgebras k) _⦋0⦌} (s : ∀ i, Edge x (z i)) (hs : ∀ i, IsSmooth (s i).edge)
    (hsurj : ∀ p : PrimeSpectrum ((piZeroChain x).obj (0 : Fin 1)), ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (hom ((s i).map (piZero k))).hom.toRingHom))
    (hN : ∀ i, IsNoetherianRing ((piZeroChain (z i)).obj (0 : Fin 1)) ∧
      ∀ n, Module.Finite ((piZeroChain (z i)).obj (0 : Fin 1))
        (homotopyGroup n (z i) (0 : Fin 1))) :
    IsNoetherianRing ((piZeroChain x).obj (0 : Fin 1)) ∧
      ∀ n, Module.Finite ((piZeroChain x).obj (0 : Fin 1)) (homotopyGroup n x (0 : Fin 1)) := by
  have hsrc (i : ι) : (piZeroChain x).obj (0 : Fin 1) =
      (piZeroChain (s i).edge).obj (0 : Fin 2) := piZeroChain_source (s i)
  let F (i : ι) : (piZeroChain x).obj (0 : Fin 1) →+* (piZeroChain (s i).edge).obj (1 : Fin 2) :=
    (piZeroMap (s i).edge).comp (eqToHom (hsrc i)).hom.toRingHom
  have hcover : ∀ p, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (F i)) := fun p => by
    obtain ⟨i, q, rfl⟩ := hsurj p
    obtain ⟨h₁, h₂, h⟩ := hom_map_piZero (s i)
    refine ⟨i, PrimeSpectrum.comap (eqToHom h₂).hom.toRingHom q, ?_⟩
    rw [h]
    exact (PrimeSpectrum.comap_comp_apply _ _ q).symm
  have htgt (i : ι) : IsNoetherianRing ((piZeroChain (s i).edge).obj (1 : Fin 2)) ∧
      ∀ n, Module.Finite ((piZeroChain (s i).edge).obj (1 : Fin 2))
        (homotopyGroup n (s i).edge (1 : Fin 2)) :=
    (noetherian_finite_map_iff (SimplexCategory.δ 0).op (s i).edge (0 : Fin 1)
      (j := (1 : Fin 2)) rfl).1 (by
      have h := hN i
      rw [← (s i).tgt_eq] at h
      exact h)
  exact noetherian_finite_of_faces (SimplexCategory.δ 1).op (0 : Fin 1) (j := (0 : Fin 2))
    (j' := (1 : Fin 2)) rfl (Fin.zero_le (1 : Fin 2)) (fun i => (s i).edge) (fun i => (s i).src_eq)
    (fun i => (hs i).2) (fun i => (hs i).1.2) hsrc hcover htgt

end animatedAlgebras

namespace Prestack

open animatedAlgebras

variable {Y : Prestack k}

/-- **The base changes of a smooth atlas to a smooth point.**  A smooth point has smooth maps to
affines smooth over the members of an atlas, jointly surjective on the spectra of components. -/
theorem exists_smooth_cover_of_isSmoothPoint {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}
    (hv : IsSmoothAtlas Y v) {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y) :
    ∃ (t : ι → Y.points _⦋0⦌) (e : ∀ i, Edge y (t i)) (f : ∀ i, Edge (v i) (t i)),
      (∀ i, IsSmooth (Y.proj.app _ (e i).edge)) ∧ (∀ i, IsSmooth (Y.proj.app _ (f i).edge)) ∧
      ∀ p : PrimeSpectrum ((piZeroChain (Y.proj.app _ y)).obj (0 : Fin 1)), ∃ i,
        p ∈ Set.range (PrimeSpectrum.comap
          (hom (((e i).map Y.proj).map (piZero k))).hom.toRingHom) := by
  have := Y.quasicategory_points
  obtain ⟨hmor, hsurj⟩ := hv
  choose c hc hcs using fun i => (hmor i).exists_initial y
  let fy := altSlice.forget (SSet.const y : Δ[0] ⟶ Y.points)
  suffices key : ∀ i, ∃ f : Edge (v i) (fy.app _ (c i).1.2), IsSmooth (Y.proj.app _ f.edge) by
    choose f hf using key
    refine ⟨_, fun i => slicePointEdge (c i).1.2, f, hcs, hf, fun p => ?_⟩
    obtain ⟨i, z, e, e', q, rfl⟩ := hsurj y p
    -- a common point of the two affines
    obtain ⟨ω, hω₁, hω, -⟩ := (isCoCartesianFibration_of_leftFibrations
      (altSlice.leftFibrations_forget (SSet.const y : Δ[0] ⟶ Y.points))).2 (identityPoint y) e.edge
        (e.src_eq.trans (SSet.yonedaEquiv_const y).symm)
    obtain ⟨ω', -, hω', -⟩ := (isCoCartesianFibration_of_leftFibrations
      (altSlice.leftFibrations_forget (SSet.const (v i) : Δ[0] ⟶ Y.points))).2
        (identityPoint (v i)) e'.edge (e'.src_eq.trans (SSet.yonedaEquiv_const (v i)).symm)
    let a : Edge (identityPoint y) ((altSlice (SSet.const y : Δ[0] ⟶ Y.points)).δ 0 ω) :=
      Edge.mk ω hω₁ rfl
    let P := pointFibreProduct (altSlice.forget (SSet.const (v i) : Δ[0] ⟶ Y.points)) y
    let w : (P : SSet.{u + 1}) _⦋0⦌ :=
      ⟨((altSlice (SSet.const (v i) : Δ[0] ⟶ Y.points)).δ 0 ω',
        (altSlice (SSet.const y : Δ[0] ⟶ Y.points)).δ 0 ω), by
        change (altSlice.forget _).app _ _ = (altSlice.forget _).app _ _
        rw [δ_naturality_apply, δ_naturality_apply, hω, hω', e.tgt_eq, e'.tgt_eq]⟩
    obtain ⟨l⟩ := (hc i).nonempty_edge w
    obtain ⟨b⟩ := (HomInitial.isStronglyInitial_identity y).nonempty_edge (c i).1.2
    let G := Y.proj ≫ piZero k
    let l₂ := l.map (P.ι ≫ CartesianMonoidalCategory.snd _ _)
    have hcomp := hom_map_map_comp fy G (HomInitial.isStronglyInitial_identity y) b l₂ a
    have hb : hom ((slicePointEdge (c i).1.2).map G) = eqToHom _ ≫ hom ((b.map fy).map G) :=
      slicePointEdge_hom G b
    have he : hom (e.map G) = eqToHom _ ≫ hom ((a.map fy).map G) ≫ eqToHom _ :=
      hom_congr (e.map G) ((a.map fy).map G)
        (congrArg (G.app _) (SSet.yonedaEquiv_const y).symm)
        (congrArg (G.app _) (by
          change z = fy.app _ _
          rw [δ_naturality_apply, hω, e.tgt_eq]))
        (congrArg (G.app _) hω.symm)
    obtain ⟨t, ht⟩ := exists_eq_comp hb hcomp he
    refine ⟨i, PrimeSpectrum.comap t.hom.toRingHom q, ?_⟩
    refine (PrimeSpectrum.comap_comp_apply _ _ q).symm.trans ?_
    exact congrArg (fun g => PrimeSpectrum.comap g q)
      (congrArg (fun g => g.hom.toRingHom) ht).symm
  intro i
  obtain ⟨c', hc', hcs'⟩ := hy.exists_initial (v i)
  let fv := altSlice.forget (SSet.const (v i) : Δ[0] ⟶ Y.points)
  let P := pointFibreProduct fv y
  let P' := pointFibreProduct fy (v i)
  let swap : (P' : SSet.{u + 1}) ⟶ (P : SSet.{u + 1}) :=
    Subcomplex.lift (CartesianMonoidalCategory.lift (P'.ι ≫ CartesianMonoidalCategory.snd _ _)
      (P'.ι ≫ CartesianMonoidalCategory.fst _ _)) (by
        rintro d _ ⟨x, rfl⟩
        exact x.2.symm)
  have : IsIso swap :=
    ⟨Subcomplex.lift (CartesianMonoidalCategory.lift (P.ι ≫ CartesianMonoidalCategory.snd _ _)
      (P.ι ≫ CartesianMonoidalCategory.fst _ _)) (by
        rintro d _ ⟨x, rfl⟩
        exact x.2.symm), rfl, rfl⟩
  have hw := (isStronglyInitial_app_iff_of_isIso swap c').2 hc'
  obtain ⟨l⟩ := hw.nonempty_edge (c i)
  obtain ⟨l'⟩ := (hc i).nonempty_edge (swap.app _ c')
  let H := P.ι ≫ CartesianMonoidalCategory.snd _ _ ≫ fy ≫ Y.proj
  have hl : InfinityCat.IsInvertibleEdge (l.map H) := by
    obtain ⟨t⟩ := hw.nonempty_compStruct l l' (Edge.id _)
    obtain ⟨t'⟩ := (hc i).nonempty_compStruct l' l (Edge.id _)
    exact ⟨l'.map H, l'.map H,
      ⟨Edge.map_id (swap.app _ c') H ▸ t.map H⟩, ⟨Edge.map_id (c i) H ▸ t'.map H⟩⟩
  let j : Edge (fy.app _ (swap.app _ c').1.2) (fy.app _ (c i).1.2) :=
    l.map (P.ι ≫ CartesianMonoidalCategory.snd _ _ ≫ fy)
  let a : Edge (v i) (fy.app _ (swap.app _ c').1.2) :=
    Edge.mk (slicePointEdge c'.1.2).edge (slicePointEdge c'.1.2).src_eq
      ((slicePointEdge c'.1.2).tgt_eq.trans c'.2.symm)
  obtain ⟨f, hf⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := Y.points)
    (Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Y.points) a.toTruncated ≫
      Truncated.HomotopyCategory.homMk (V := (truncation 2).obj Y.points) j.toTruncated)
  obtain ⟨T⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff a j f).2 hf.symm
  let T' := T.map Y.proj
  have h := isSmooth_δ_one T'.simplex (by rw [T'.d₂]; exact hcs')
    (by rw [T'.d₀]; exact isSmooth_of_isInvertibleEdge _ hl)
  rw [T'.d₁] at h
  exact ⟨f, h⟩

/-- **The affines smooth over a prestack with a finite atlas are finite.**  If the members of a
smooth atlas have Noetherian components and finite homotopy groups, then so has every smooth
point. -/
theorem noetherian_finite_of_isSmoothPoint {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}
    (hv : IsSmoothAtlas Y v)
    (hvfin : ∀ i, IsNoetherianRing ((piZeroChain (Y.proj.app _ (v i))).obj (0 : Fin 1)) ∧
      ∀ n, Module.Finite ((piZeroChain (Y.proj.app _ (v i))).obj (0 : Fin 1))
        (homotopyGroup n (Y.proj.app _ (v i)) (0 : Fin 1)))
    {y : Y.points _⦋0⦌} (hy : IsSmoothPoint Y y) :
    IsNoetherianRing ((piZeroChain (Y.proj.app _ y)).obj (0 : Fin 1)) ∧
      ∀ n, Module.Finite ((piZeroChain (Y.proj.app _ y)).obj (0 : Fin 1))
        (homotopyGroup n (Y.proj.app _ y) (0 : Fin 1)) := by
  obtain ⟨t, e, f, he, hf, hsurj⟩ := exists_smooth_cover_of_isSmoothPoint hv hy
  exact noetherian_finite_of_smooth_cover (fun i => (e i).map Y.proj) he hsurj fun i =>
    (hf i).noetherian_finite_target ((f i).map Y.proj).src_eq ((f i).map Y.proj).tgt_eq (hvfin i)

end Prestack

end DerivedGeometry

end
