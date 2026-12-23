import Canon.CobordismLow.Structured.Proofs.Local.DiagonalWeakEquivalence

/-!
# Orbit products of a simplicial set and a diagram

A group acts on a simplicial set `S` and on a diagram `P`. In each simplicial degree `q` the
orbits of `S q × P` form a diagram, a disjoint union of copies of `P` as soon as the action on
`S q` is free. A compatible family of maps out of the copies of `P` descends to the orbits and
is local there when it is local on representatives; so is then its diagonal.

## Main definitions

* `CobordismLow.Local.orbitDiagram σ ρ`: the simplicial diagram `q ↦ (S q × P) / Γ`.
* `CobordismLow.Local.orbitDesc`: the map out of it of a compatible family of maps.

## Main results

* `CobordismLow.Local.isLocal_orbitDesc_app`: locality from a set of representatives.
* `CobordismLow.Local.isLocal_diagonal_orbitDesc`: the diagonal is then local.
-/

open CategoryTheory Simplicial Opposite

namespace CobordismLow.Local

variable {N : ℕ}

variable {Γ : Type} [Group Γ] {S : SSet.{0}} (σ : Γ →* Aut S) {P : Diagram N} (ρ : Γ →* Aut P)

/-- A simplex of `S` and one of `P` are related to their translates by each element. -/
def OrbitRel (q : SimplexCategoryᵒᵖ) (d : Index N) (l : SimplexCategoryᵒᵖ)
    (z w : S.obj q × (P.obj d).obj l) : Prop :=
  ∃ g : Γ, w = ((σ g).hom.app q z.1, ((ρ g).hom.app d).app l z.2)

/-- The orbits of a simplex of `S` and one of `P`. -/
def Orbits (q : SimplexCategoryᵒᵖ) (d : Index N) (l : SimplexCategoryᵒᵖ) : Type :=
  Quot (OrbitRel σ ρ q d l)

variable {σ ρ} in
/-- The orbit of a pair. -/
def Orbits.mk {q : SimplexCategoryᵒᵖ} {d : Index N} {l : SimplexCategoryᵒᵖ} (s : S.obj q)
    (x : (P.obj d).obj l) : Orbits σ ρ q d l :=
  Quot.mk _ (s, x)

/-- A translated pair has the same orbit. -/
theorem Orbits.mk_smul {q : SimplexCategoryᵒᵖ} {d : Index N} {l : SimplexCategoryᵒᵖ} (g : Γ)
    (s : S.obj q) (x : (P.obj d).obj l) :
    Orbits.mk (σ := σ) (ρ := ρ) ((σ g).hom.app q s) (((ρ g).hom.app d).app l x) =
      Orbits.mk s x :=
  (Quot.sound ⟨g, rfl⟩ : Quot.mk (OrbitRel σ ρ q d l) (s, x) = _).symm

/-- Maps out of the orbits are determined on the pairs. -/
theorem Orbits.hom_ext {q : SimplexCategoryᵒᵖ} {d : Index N} {l : SimplexCategoryᵒᵖ} {α : Type}
    {f g : Orbits σ ρ q d l ⟶ α}
    (h : ∀ s x, f (Orbits.mk s x) = g (Orbits.mk s x)) : f = g := by
  ext z
  induction z using Quot.ind with
  | _ z => exact h z.1 z.2

/-- The orbits in one simplicial degree of `S`, as simplicial sets in a given index. -/
def orbitSpace (q : SimplexCategoryᵒᵖ) (d : Index N) : SSet.{0} where
  obj := Orbits σ ρ q d
  map {l l'} f := ↾(Quot.map (fun z ↦ (z.1, (P.obj d).map f z.2)) fun z _ ⟨g, hg⟩ ↦
    ⟨g, hg ▸ Prod.ext rfl (NatTrans.naturality_apply ((ρ g).hom.app d) f z.2).symm⟩)
  map_id l := by
    ext z
    induction z using Quot.ind with
    | _ z => exact (congrArg (Orbits.mk (σ := σ) (ρ := ρ) z.1) (((P.obj d).map_id_apply l z.2)) :)
  map_comp f g := by
    ext z
    induction z using Quot.ind with
    | _ z => exact (congrArg (Orbits.mk (σ := σ) (ρ := ρ) z.1)
        (((P.obj d).map_comp_apply f g z.2)) :)

/-- The orbits in one simplicial degree of `S`, as a diagram. -/
def orbitLevel (q : SimplexCategoryᵒᵖ) : Diagram N where
  obj := orbitSpace σ ρ q
  map a :=
    { app := fun l ↦ ↾(Quot.map (fun z ↦ (z.1, (P.map a).app l z.2)) fun z _ ⟨g, hg⟩ ↦
        ⟨g, hg ▸ Prod.ext rfl (ConcreteCategory.congr_hom
          (NatTrans.congr_app ((ρ g).hom.naturality a) l) z.2).symm⟩)
      naturality := fun _ _ f ↦ Orbits.hom_ext σ ρ fun s x ↦
        (congrArg (Orbits.mk (σ := σ) (ρ := ρ) s) ((NatTrans.naturality_apply (P.map a) f x)) :) }
  map_id d := NatTrans.ext (funext fun l ↦ Orbits.hom_ext σ ρ fun s x ↦
    (congrArg (Orbits.mk (σ := σ) (ρ := ρ) s) ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (P.map_id d) l) x)) :))
  map_comp a b := NatTrans.ext (funext fun l ↦ Orbits.hom_ext σ ρ fun s x ↦
    (congrArg (Orbits.mk (σ := σ) (ρ := ρ) s) ((ConcreteCategory.congr_hom
      (NatTrans.congr_app (P.map_comp a b) l) x)) :))

/-- The orbits of the pairs of a simplex of `S` and one of `P`, as a simplicial diagram. -/
def orbitDiagram : SimplexCategoryᵒᵖ ⥤ Diagram N where
  obj := orbitLevel σ ρ
  map θ :=
    { app := fun _ ↦
        { app := fun _ ↦ ↾(Quot.map (fun z ↦ (S.map θ z.1, z.2)) fun z _ ⟨g, hg⟩ ↦
            ⟨g, hg ▸ Prod.ext (NatTrans.naturality_apply (σ g).hom θ z.1).symm rfl⟩)
          naturality := fun _ _ _ ↦ Orbits.hom_ext σ ρ fun _ _ ↦ rfl }
      naturality := fun _ _ _ ↦ NatTrans.ext (funext fun _ ↦
        Orbits.hom_ext σ ρ fun _ _ ↦ rfl) }
  map_id q := NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    Orbits.hom_ext σ ρ fun s x ↦
      (congrArg (Orbits.mk (σ := σ) (ρ := ρ) · x) (S.map_id_apply q s) :)))
  map_comp θ τ := NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    Orbits.hom_ext σ ρ fun s x ↦
      (congrArg (Orbits.mk (σ := σ) (ρ := ρ) · x) (S.map_comp_apply θ τ s) :)))

/-- The copy of `P` at a simplex of `S`, in the orbits. -/
def orbitι {q : SimplexCategoryᵒᵖ} (s : S.obj q) : P ⟶ (orbitDiagram σ ρ).obj q where
  app _ :=
    { app := fun _ ↦ ↾fun x ↦ Orbits.mk s x
      naturality := fun _ _ _ ↦ rfl }
  naturality _ _ _ := rfl

section Desc

variable {σ ρ} {Z : SimplexCategoryᵒᵖ ⥤ Diagram N} (f : ∀ q, S.obj q → (P ⟶ Z.obj q))
  (hg : ∀ q g s, (ρ g).hom ≫ f q ((σ g).hom.app q s) = f q s)
  (hθ : ∀ {q q'} (θ : q ⟶ q') (s : S.obj q), f q' (S.map θ s) = f q s ≫ Z.map θ)

include hg hθ in
/-- The map out of the orbits of a family of maps out of the copies of `P` which is invariant
and natural in the simplex. -/
def orbitDesc : orbitDiagram σ ρ ⟶ Z where
  app q :=
    { app := fun d ↦
        { app := fun l ↦ ↾(Quot.lift (fun z ↦ ((f q z.1).app d).app l z.2)
            fun z w ⟨g, h⟩ ↦ by
              subst h
              exact (ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
                (hg q g z.1) d) l) z.2).symm)
          naturality := fun l l' u ↦ Orbits.hom_ext σ ρ fun s x ↦
            NatTrans.naturality_apply ((f q s).app d) u x }
      naturality := fun d d' a ↦ NatTrans.ext (funext fun l ↦
        Orbits.hom_ext σ ρ fun s x ↦
          ConcreteCategory.congr_hom (NatTrans.congr_app ((f q s).naturality a) l) x) }
  naturality q q' θ := NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun l ↦
    Orbits.hom_ext σ ρ fun s x ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app (hθ θ s) d) l) x))

/-- The map out of the orbits restricts to the family. -/
@[reassoc]
theorem orbitι_desc {q : SimplexCategoryᵒᵖ} (s : S.obj q) :
    orbitι σ ρ s ≫ (orbitDesc f hg hθ).app q = f q s :=
  rfl

/-- With a set of representatives of a free action the map out of the orbits is the map out of
the copies at the representatives, up to isomorphism. -/
theorem isLocal_orbitDesc_app {q : SimplexCategoryᵒᵖ} {J : Type} (u : J → S.obj q)
    (hu : Function.Bijective fun z : Γ × J ↦ (σ z.1).hom.app q (u z.2))
    (h : IsLocal (sigmaDesc fun j ↦ f q (u j))) : IsLocal ((orbitDesc f hg hθ).app q) := by
  let e : sigmaDiagram (fun _ : J ↦ P) ⟶ (orbitDiagram σ ρ).obj q :=
    sigmaDesc fun j ↦ orbitι σ ρ (u j)
  let E := Equiv.ofBijective _ hu
  have hE : ∀ g s, E.symm ((σ g).hom.app q s) = (g * (E.symm s).1, (E.symm s).2) := fun g s ↦
    E.injective (by
      rw [Equiv.apply_symm_apply]
      change _ = (σ (g * _)).hom.app q _
      rw [map_mul]
      exact congrArg ((σ g).hom.app q) (E.apply_symm_apply s).symm)
  have : IsIso e := isIso_of_bijective e fun d l ↦ by
    let back : Orbits σ ρ q d l → Σ _ : J, (P.obj d).obj l :=
      Quot.lift (fun z ↦ ⟨(E.symm z.1).2, ((ρ (E.symm z.1).1).inv.app d).app l z.2⟩)
        fun z w ⟨g, hw⟩ ↦ by
          subst hw
          simp only [hE, map_mul]
          refine congrArg (Sigma.mk _) (congrArg (((ρ (E.symm z.1).1).inv.app d).app l) ?_)
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app
            (NatTrans.congr_app (ρ g).hom_inv_id d) l) z.2).symm
    refine ⟨Function.LeftInverse.injective (g := back) fun ⟨j, x⟩ ↦ ?_, fun z ↦ ?_⟩
    · have hj : E.symm (u j) = (1, j) := E.injective (by
        rw [Equiv.apply_symm_apply]
        change _ = (σ 1).hom.app q (u j)
        rw [map_one]
        rfl)
      change (⟨(E.symm (u j)).2, ((ρ (E.symm (u j)).1).inv.app d).app l x⟩ :
        Σ _ : J, (P.obj d).obj l) = ⟨j, x⟩
      rw [hj, map_one]
      rfl
    · induction z using Quot.ind with
      | _ z =>
        refine ⟨⟨(E.symm z.1).2, ((ρ (E.symm z.1).1).inv.app d).app l z.2⟩, ?_⟩
        refine (Orbits.mk_smul σ ρ (E.symm z.1).1 _ _).symm.trans ?_
        exact congrArg₂ (Orbits.mk (σ := σ) (ρ := ρ)) (E.apply_symm_apply z.1)
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (NatTrans.congr_app (ρ (E.symm z.1).1).inv_hom_id d) l) z.2)
  refine (isLocal_of_isIso e).of_comp_left ?_
  convert h using 1
  exact sigma_hom_ext fun _ ↦ rfl

/-- If in every degree the maps at a set of representatives of a free action are jointly local,
the diagonal of the map out of the orbits is local. -/
theorem isLocal_diagonal_orbitDesc {J : SimplexCategoryᵒᵖ → Type} (u : ∀ q, J q → S.obj q)
    (hu : ∀ q, Function.Bijective fun z : Γ × J q ↦ (σ z.1).hom.app q (u q z.2))
    (h : ∀ q, IsLocal (sigmaDesc fun j ↦ f q (u q j))) :
    IsLocal (diagonal.map (orbitDesc f hg hθ)) :=
  isLocal_diagonal_map_of_isLocal _ fun q ↦ isLocal_orbitDesc_app f hg hθ (u q) (hu q) (h q)

end Desc

end CobordismLow.Local
