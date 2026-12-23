/-
The radial diagram acts as the identity on dotted cobordisms and on their formal complexes.
-/
import Canon.BarNatan.DottedOperation
import Canon.Lemmas.BarNatan.ComplexOperation
import Canon.Lemmas.BarNatan.DottedGrading
import Canon.Lemmas.BarNatan.DottedPlanarFunctor
import Canon.Lemmas.BarNatan.DottedPlanarMap
import Canon.Lemmas.BarNatan.DottedPlanarUnique
import Canon.Lemmas.BarNatan.GradedCube
import Canon.Lemmas.BarNatan.MovieSameCurveNat
import Canon.Lemmas.BarNatan.PlanarRadial
import Canon.Lemmas.BarNatan.PlanarSubst
import Canon.Lemmas.BarNatan.PlanarUnit

/-!
# The laws of the operations of planar arc diagrams on dotted cobordisms

Replacing every dot by `N` handles commutes with planar composition, and a dotted cobordism is
determined by the cobordisms obtained in this way.  So the unit law, the invariance under the
renaming of holes and the associativity of planar composition of cobordisms, which hold up to
the renaming of the closed curves of the glued smoothings, pass to dotted cobordisms.

The product cobordisms of these renamings have degree `0`, so they are isomorphisms of the
category `BarNatan.ShiftedDotted R k` between smoothings with the same degree shift.  For the
radial diagram they are natural in all morphisms, and so the operation of the radial diagram on
the formal complexes over the dotted cobordisms of degree `0` sends every complex to an
isomorphic one: the unit law of a planar algebra (Bar-Natan, *Khovanov's homology for tangles
and cobordisms*, Theorem 2, for the category `Cob³•/l` of Section 11.2).

## Main results

* `BarNatan.ArcDiagram.ofIso_radialIso_comp`, `BarNatan.ArcDiagram.ofIso_reindexIso_symm_comp`,
  `BarNatan.ArcDiagram.ofIso_nestIso_comp`: the radial diagram acts as the identity on dotted
  cobordisms, renaming the holes does not change the operation, and the operations are
  associative, up to the renaming of loops.
* `BarNatan.ShiftedDotted.isoOfIso`: a renaming of loops as an isomorphism of degree `0`.
* `BarNatan.ArcDiagram.dotlMap_radial_comp`: the radial diagram acts as the identity on the
  morphisms of `Cob³•/l`.
* `BarNatan.ArcDiagram.shiftedDotOpRadialIso`: the functor of the radial diagram is naturally
  isomorphic to the identity.
* `BarNatan.PlanarArcDiagram.nonempty_dottedComplexOp_radial_iso`: the unit law for the
  operations on formal complexes of dotted cobordisms.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

namespace DottedCobordism

variable {O₁ O₁' O₂ O₂' : Smoothing k}

/-- A dotted cobordism that, with every dot replaced by any number of handles, is another
dotted cobordism with the loops of its two ends renamed, is carried to it by the product
cobordisms of the renamings. -/
theorem ofIso_comp_eq_comp_ofIso (a : O₁.Iso O₁') (b : O₂.Iso O₂') (M : DottedCobordism O₁ O₂)
    (M' : DottedCobordism O₁' O₂') (h : ∀ N, M'.weigh N = (M.weigh N).transport a b) :
    (ofCobordism (Cobordism.ofIso a)).comp M' = M.comp (ofCobordism (Cobordism.ofIso b)) :=
  eq_of_weigh_eq fun N => by
    rw [weigh_comp, weigh_comp, weigh_ofCobordism, weigh_ofCobordism]
    exact Cobordism.ofIso_comp_eq_comp_ofIso a b _ _ (h N)

/-- The product cobordism to a copy with renamed loops, without dots, has degree `0`. -/
theorem deg_ofCobordism_ofIso (a : O₁.Iso O₁') : (ofCobordism (Cobordism.ofIso a)).deg = 0 := by
  rw [deg_eq_degree, degree_ofCobordism, Cobordism.degree_ofIso]

end DottedCobordism

namespace ArcDiagram

/-- **The radial diagram acts as the identity on dotted cobordisms**, up to the renaming of
loops: the dotted cobordism `C` placed into the hole of the radial diagram is carried to `C` by
the product cobordisms of the renamings `radialIso`. -/
theorem ofIso_radialIso_comp {O O' : Smoothing k} (C : DottedCobordism O O') :
    (DottedCobordism.ofCobordism (Cobordism.ofIso (radialIso O))).comp C =
      ((radial k).dotMap fun _ => C).comp
        (DottedCobordism.ofCobordism (Cobordism.ofIso (radialIso O'))) :=
  DottedCobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ fun N => by
    rw [weigh_dotMap _ (isDrawable_radial k)]
    exact radial_map_eq_transport (C.weigh N)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}

/-- **Renaming the holes of a planar arc diagram does not change its operation on dotted
cobordisms**, up to the renaming of loops. -/
theorem ofIso_reindexIso_symm_comp {ι' : Type} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) {O O' : ∀ i, Smoothing (ks i)}
    (C : ∀ i, DottedCobordism (O i) (O' i)) :
    (DottedCobordism.ofCobordism (Cobordism.ofIso (reindexIso e D O).symm)).comp
        ((D.reindex e).dotMap fun j => C (e.symm j)) =
      (D.dotMap C).comp
        (DottedCobordism.ofCobordism (Cobordism.ofIso (reindexIso e D O').symm)) :=
  DottedCobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ fun N => by
    rw [weigh_dotMap _ hD, weigh_dotMap _ (hD.reindex e)]
    exact reindex_map_eq_transport e D O O' fun i => (C i).weigh N

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ls : ∀ i, κ i → ℕ}

/-- **The operations of planar arc diagrams on dotted cobordisms are associative**, up to the
renaming of loops: placing dotted cobordisms into the holes of planar arc diagrams `E i` and
the results into the holes of a planar arc diagram `D` gives the dotted cobordism obtained by
placing them into the holes of the diagram `D.subst E`, through the product cobordisms of the
renamings `nestIso`. -/
theorem ofIso_nestIso_comp (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))
    (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)
    {O O' : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2)} (C : ∀ x, DottedCobordism (O x) (O' x)) :
    (DottedCobordism.ofCobordism (Cobordism.ofIso (nestIso D E (fun i => (hE i).smoothing_pair)
        hD.smoothing_pair (hD.subst hE).smoothing_pair O))).comp ((D.subst E).dotMap C) =
      (D.dotMap fun i => (E i).dotMap fun j => C ⟨i, j⟩).comp
        (DottedCobordism.ofCobordism (Cobordism.ofIso (nestIso D E
          (fun i => (hE i).smoothing_pair) hD.smoothing_pair (hD.subst hE).smoothing_pair O'))) :=
  DottedCobordism.ofIso_comp_eq_comp_ofIso _ _ _ _ fun N =>
    have h : (D.dotMap fun i => (E i).dotMap fun j => C ⟨i, j⟩).weigh N =
        D.nestedMap E fun x => (C x).weigh N :=
      (weigh_dotMap _ hD N _).trans
        (congrArg D.map (funext fun i => weigh_dotMap _ (hE i) N fun j => C ⟨i, j⟩))
    (weigh_dotMap _ (hD.subst hE) N C).trans
      ((subst_map_eq_transport_nestIso D E hD hE fun x => (C x).weigh N).trans
        (congrArg (Cobordism.transport _ _) h.symm))

end ArcDiagram

variable (R : Type) [CommRing R]

namespace ShiftedDotted

variable {O O' : Smoothing k}

/-- The class of the product cobordism of a renaming of loops is of degree `0` between the two
smoothings with the same degree shift. -/
theorem homMk_ofIso_mem_shiftedHom (a : O.Iso O') {m m' : ℤ} (h : m = m') :
    Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso a)) ∈
      Cob3Dotl.shiftedHom R ⟨Cob3Dotl.of R O, m⟩ ⟨Cob3Dotl.of R O', m'⟩ := by
  have h1 := Cob3Dotl.homMk_mem_homogeneous (R := R)
    (DottedCobordism.ofCobordism (Cobordism.ofIso a))
  rw [DottedCobordism.deg_ofCobordism_ofIso, ← sub_eq_zero.2 h] at h1
  exact h1

/-- The product cobordism of a renaming of the loops of a smoothing, as an isomorphism between
the two smoothings with the same degree shift. -/
noncomputable def isoOfIso (a : O.Iso O') {m m' : ℤ} (h : m = m') :
    of R O m ≅ of R O' m' where
  hom := homMk R (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso a)))
    (homMk_ofIso_mem_shiftedHom R a h)
  inv := homMk R (Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso a.symm)))
    (homMk_ofIso_mem_shiftedHom R a.symm h.symm)
  hom_inv_id := (forget R k).map_injective
    ((Cob3Dotl.homMk_comp R _ _).trans ((congrArg (Cob3Dotl.homMk R)
      ((DottedCobordism.ofCobordism_comp _ _).symm.trans (congrArg DottedCobordism.ofCobordism
        (Cobordism.ofIso_comp_ofIso_symm a)))).trans (Cob3Dotl.homMk_id R O)))
  inv_hom_id := (forget R k).map_injective
    ((Cob3Dotl.homMk_comp R _ _).trans ((congrArg (Cob3Dotl.homMk R)
      ((DottedCobordism.ofCobordism_comp _ _).symm.trans (congrArg DottedCobordism.ofCobordism
        (Cobordism.ofIso_symm_comp_ofIso a)))).trans (Cob3Dotl.homMk_id R O')))

end ShiftedDotted

namespace ArcDiagram

/-- The operation of a planar arc diagram on the dotted cobordisms of degree `0` is additive in
the morphism placed into each hole. -/
theorem isSlotAdditive_shiftedDotOp {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ}
    (D : ArcDiagram ι ks k) (hD : D.IsDrawable) : IsSlotAdditive (D.shiftedDotOp (R := R) hD) := by
  intro X Y f i g h
  have key : ∀ u : X i ⟶ Y i, (fun j => (Function.update f i u j).hom) =
      Function.update (fun j => (f j).hom) i u.hom := fun u =>
    funext fun j => Function.apply_update (fun j (u : X j ⟶ Y j) => u.hom) f i u j
  refine WideSubcategory.hom_ext _ ?_
  change D.dotlMap R hD (fun j => (Function.update f i (g + h) j).hom) =
    D.dotlMap R hD (fun j => (Function.update f i g j).hom) +
      D.dotlMap R hD (fun j => (Function.update f i h j).hom)
  rw [key, key, key]
  exact D.dotlMap_update_add R hD (X := fun j => (X j).obj.obj) (Y := fun j => (Y j).obj.obj)
    (fun j => (f j).hom) i g.hom h.hom

/-- **The radial diagram acts as the identity on the morphisms of `Cob³•/l`**, up to the
renaming of loops: the classes of the product cobordisms of the renamings `radialIso` carry
the morphism `g` placed into the hole of the radial diagram to `g`. -/
theorem dotlMap_radial_comp (h : (radial k).IsDrawable) {O O' : Smoothing k}
    (g : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    (radial k).dotlMap R h (X := fun _ => Cob3Dotl.of R O) (Y := fun _ => Cob3Dotl.of R O')
        (fun _ => g) ≫
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (radialIso O'))) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (radialIso O))) ≫ g := by
  have hc : ∀ g : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O',
      (fun _ : Fin 1 => g) = Function.update (fun _ : Fin 1 => (0 : Cob3Dotl.of R O ⟶
        Cob3Dotl.of R O')) 0 g := fun g => funext fun i => by
    rw [Subsingleton.elim i 0, Function.update_self]
  refine Cob3Dotl.hom_induction R (P := fun g =>
    (radial k).dotlMap R h (X := fun _ => Cob3Dotl.of R O) (Y := fun _ => Cob3Dotl.of R O')
        (fun _ => g) ≫
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (radialIso O'))) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (radialIso O))) ≫ g)
    ?_ (fun C => ?_) (fun g₁ g₂ h₁ h₂ => ?_) (fun a g₁ h₁ => ?_) g
  · rw [hc 0, dotlMap_update_zero, Limits.zero_comp, Limits.comp_zero]
    rfl
  · exact (congrArg (· ≫ Cob3Dotl.homMk R (DottedCobordism.ofCobordism
        (Cobordism.ofIso (radialIso O')))) ((radial k).dotlMap_homMk R h fun _ => C)).trans
      ((Cob3Dotl.homMk_comp R _ _).trans ((congrArg (Cob3Dotl.homMk R)
        (ofIso_radialIso_comp C).symm).trans (Cob3Dotl.homMk_comp R _ _).symm))
  · rw [hc (g₁ + g₂), dotlMap_update_add, ← hc g₁, ← hc g₂, Preadditive.add_comp,
      Preadditive.comp_add, h₁, h₂]
    rfl
  · rw [hc (a • g₁), dotlMap_update_smul, ← hc g₁, Linear.smul_comp, Linear.comp_smul, h₁]
    rfl

/-- The operation of the radial diagram on the dotted cobordisms of degree `0` is naturally
isomorphic to the identity, read as the projection from the product over its one hole. -/
noncomputable def shiftedDotOpRadialIso (h : (radial k).IsDrawable) :
    (radial k).shiftedDotOp (R := R) h ≅
      Pi.eval (fun _ : Fin 1 => ShiftedDotted R k) default :=
  NatIso.ofComponents
    (fun X => eqToIso (congrArg ((radial k).shiftedDotOp (R := R) h).obj
        (funext fun i => congrArg X (Subsingleton.elim i default) :
          X = fun _ => X default)) ≪≫
      ShiftedDotted.isoOfIso R (radialIso (Cob3Dotl.smoothing R (X default).obj.obj))
        (Fin.sum_univ_one fun _ => (X default).obj.shift))
    (by
      intro X Y f
      obtain ⟨X₀, rfl⟩ : ∃ X₀, X = fun _ => X₀ :=
        ⟨X default, funext fun i => congrArg X (Subsingleton.elim i default)⟩
      obtain ⟨Y₀, rfl⟩ : ∃ Y₀, Y = fun _ => Y₀ :=
        ⟨Y default, funext fun i => congrArg Y (Subsingleton.elim i default)⟩
      obtain ⟨f₀, rfl⟩ : ∃ f₀ : X₀ ⟶ Y₀, f = fun _ => f₀ :=
        ⟨f default, funext fun i => by obtain rfl := Subsingleton.elim i default; rfl⟩
      refine (ShiftedDotted.forget R k).map_injective ?_
      change (radial k).dotlMap R h (fun _ => f₀.hom) ≫ (𝟙 _ ≫ Cob3Dotl.homMk R _) =
        (𝟙 _ ≫ Cob3Dotl.homMk R _) ≫ f₀.hom
      rw [Category.id_comp, Category.id_comp]
      exact dotlMap_radial_comp R h f₀.hom)

/-- **The radial diagram acts as the identity on formal complexes of dotted cobordisms**, up to
isomorphism of complexes. -/
theorem nonempty_dottedComplexOp_radial_iso (h : (radial k).IsDrawable)
    (Ω : Kom (Mat_ (ShiftedDotted R k))) :
    Nonempty ((radial k).dottedComplexOp h (fun _ => Ω) ≅ Ω) :=
  ⟨complexOperationCongr (isSlotAdditive_shiftedDotOp R (radial k) h) isSlotAdditive_eval
    (shiftedDotOpRadialIso R h) (fun _ => Ω) ≪≫ complexOperationUnitIso Ω⟩

end ArcDiagram

/-- **The unit law of the operations of planar arc diagrams on formal complexes of dotted
cobordisms**: a planar arc diagram whose wiring diagram is the radial diagram sends every
formal complex over the dotted cobordisms of degree `0` to an isomorphic one. -/
theorem PlanarArcDiagram.nonempty_dottedComplexOp_radial_iso
    (D : PlanarArcDiagram (Fin 1) (fun _ => k) k) (hD : D.toArcDiagram = ArcDiagram.radial k)
    (Ω : Kom (Mat_ (ShiftedDotted R k))) : Nonempty (D.dottedComplexOp (fun _ => Ω) ≅ Ω) := by
  have key : ∀ (G : ArcDiagram (Fin 1) (fun _ => k) k) (hG : G.IsDrawable),
      G = ArcDiagram.radial k → Nonempty (G.dottedComplexOp hG (fun _ => Ω) ≅ Ω) := by
    rintro G hG rfl
    exact ArcDiagram.nonempty_dottedComplexOp_radial_iso R hG Ω
  exact key D.toArcDiagram D.planar hD

end BarNatan
