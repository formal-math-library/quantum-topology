import Canon.AlgebraicTopology.Spectrum.Equivariant.CofiberSequence


universe w u v v'

open CategoryTheory OnePoint Topology unitInterval

noncomputable section

namespace CoordinateFree.GPrespectrum.FurtherChecks2

variable {G : Type w} [Group G] [TopologicalSpace G] {U : Type u} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

theorem suspensionMap_eq_classMap_comp {X L : GPrespectrum.{w, u, v} 𝒰}
    {Z : GPrespectrum.{w, u, v'} 𝒰} (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s)
    (hP : P.IsSmash) (Q : L.Pairing Z (∞ : OnePoint ℝ) fun _ s => s)
    (H : Subgroup G) (T : 𝒰.indexingSet) (n : ℕ) (η : X ⟶ L)
    (hη : ∀ W x s, Q.map W (η.toHom.map W x, s) = P.map W (x, s)) :
    P.classMap H T n (Fin.last n) = Q.classMap H T n (Fin.last n) ∘ StableClasses.map η := by
  funext z
  induction z using Quot.ind with | mk g => ?_
  show (Quot.mk _ ⟨g.1, P.suspRep (Fin.last n) g.2⟩ : Z.homotopyGroup H T (n + 1)) =
    Quot.mk _ ⟨g.1, Q.suspRep (Fin.last n) (g.2.map η)⟩
  congr 2
  ext x
  exact (hη _ _ _).symm

theorem exists_unit_suspensionMap_eq {X L : GPrespectrum.{w, u, v} 𝒰}
    {Z : GPrespectrum.{w, u, v'} 𝒰} (P : X.Pairing Z (∞ : OnePoint ℝ) fun _ s => s)
    (hP : P.IsSmash) (Q : L.Pairing Z (∞ : OnePoint ℝ) fun _ s => s) (hQ : Q.IsLoop)
    (H : Subgroup G) (T : 𝒰.indexingSet) (n : ℕ) :
    ∃ η : X ⟶ L, (∀ W x s, Q.map W (η.toHom.map W x, s) = P.map W (x, s)) ∧
      P.classMap H T n (Fin.last n) = Q.classMap H T n (Fin.last n) ∘ StableClasses.map η := by
  have hm : ∀ W, ∃ m : C(X.space W, L.space W), ∀ x s, Q.map W (m x, s) = P.map W (x, s) := by
    intro W
    let e : C(X.space W, ContinuousMap.BasedMap (∞ : OnePoint ℝ) (Z.base W)) :=
      ⟨fun x => ⟨(P.map W).curry x, P.map_infty W x⟩, (P.map W).curry.continuous.subtype_mk _⟩
    refine ⟨((IsHomeomorph.homeomorph _ (hQ W)).symm : C(_, _)).comp e, fun x s => ?_⟩
    have := (IsHomeomorph.homeomorph _ (hQ W)).apply_symm_apply ⟨(P.map W).curry x,
      P.map_infty W x⟩
    exact congrArg (fun b : ContinuousMap.BasedMap (∞ : OnePoint ℝ) (Z.base W) => b.1 s) this
  choose m hm using hm
  have inj : ∀ W (y y' : L.space W), (∀ s, Q.map W (y, s) = Q.map W (y', s)) → y = y' :=
    fun W _ _ h => (hQ W).injective (Subtype.ext (ContinuousMap.ext h))
  let η : X ⟶ L :=
    { toHom :=
        { map := m
          map_base := fun W => inj W _ _ fun s =>
            (hm W _ s).trans ((P.map_base W s).trans (Q.map_base W s).symm)
          map_structureMap := fun V W h p => inj W _ _ fun s =>
            (hm W _ s).trans ((P.map_structureMap V W h p.1 p.2 s).trans
              ((congrArg (fun z => Z.structureMap V W h (z, p.2)) (hm V p.1 s)).symm.trans
                (Q.map_structureMap V W h (m V p.1) p.2 s).symm)) }
      map_act := fun W g x => inj W _ _ fun s =>
        (hm W _ s).trans ((P.map_act W g x s).trans
          ((congrArg (Z.act W g) (hm W x s)).symm.trans (Q.map_act W g (m W x) s).symm)) }
  exact ⟨η, hm, suspensionMap_eq_classMap_comp P hP Q H T n η hm⟩

end CoordinateFree.GPrespectrum.FurtherChecks2
