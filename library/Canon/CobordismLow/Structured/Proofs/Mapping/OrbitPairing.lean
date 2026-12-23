import Canon.Lemmas.HigherCat.EquivariantPairing
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Basic

/-!
# Coherent transformations out of the orbits of a diagram and a space

A simplicial group acts on a simplicial set `S` and on every value of a diagram `F`.  The orbits
of `F d × S` form a diagram, the universal target of the pairings of `F` with `S` that do not
change when the group acts on both arguments.  Coherent transformations out of the orbits are the
same as equivariant maps from `S` to the coherent transformations out of `F`.

## Main definitions

* `CobordismLow.PairOrbit.diagram G F S`: the diagram of orbits, with the pairing
  `CobordismLow.PairOrbit.pairing`.
* `CobordismLow.PairOrbit.desc`: the map out of it given by an invariant pairing.
* `CobordismLow.PairOrbit.toEquivariant`: the comparison with the equivariant maps.

## Main results

* `CobordismLow.PairOrbit.isIso_toEquivariant`: it is an isomorphism.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open Canon.mapSpace (idSimplex)

universe u

namespace CobordismLow.PairOrbit

variable {D : Type} [SmallCategory D] (G : SSet.{u}) [GrpObj G] (F : D ⥤ SSet.{u})
  (S : SSet.{u}) [∀ d, ModObj G (F.obj d)] [ModObj G S]

/-- A pair of simplices is related to its translates. -/
def Rel (d : D) (c : SimplexCategoryᵒᵖ) (z w : (F.obj d).obj c × S.obj c) : Prop :=
  ∃ g : G.obj c, w = (smulApp G (F.obj d) g z.1, smulApp G S g z.2)

/-- The orbits in one dimension, as a simplicial set. -/
def space (d : D) : SSet.{u} where
  obj c := Quot (Rel G F S d c)
  map {c c'} θ := ↾Quot.map (fun z => ((F.obj d).map θ z.1, S.map θ z.2)) fun z _ ⟨g, hg⟩ =>
    ⟨G.map θ g, by
      subst hg
      exact Prod.ext (map_smulApp G (F.obj d) θ g z.1) (map_smulApp G S θ g z.2)⟩
  map_id c := by
    ext ⟨z⟩
    exact congrArg (Quot.mk _) (Prod.ext ((F.obj d).map_id_apply c z.1) (S.map_id_apply c z.2))
  map_comp θ τ := by
    ext ⟨z⟩
    exact congrArg (Quot.mk _)
      (Prod.ext ((F.obj d).map_comp_apply θ τ z.1) (S.map_comp_apply θ τ z.2))

variable [∀ (d d' : D) (f : d ⟶ d'), IsModHom G (F.map f)]

/-- The diagram of orbits of a diagram and a simplicial set under a simplicial group. -/
def diagram : D ⥤ SSet.{u} where
  obj d := space G F S d
  map {d d'} f :=
    { app := fun c => ↾Quot.map (fun z => ((F.map f).app c z.1, z.2)) fun z _ ⟨g, hg⟩ =>
        ⟨g, by
          subst hg
          exact Prod.ext ((isModHom_iff_smulApp G _ _ (F.map f)).1 inferInstance c g z.1) rfl⟩
      naturality := fun c c' θ => by
        ext ⟨z⟩
        exact congrArg (Quot.mk _) (Prod.ext (NatTrans.naturality_apply (F.map f) θ z.1) rfl) }
  map_id d := by
    ext c ⟨z⟩
    exact congrArg (Quot.mk _) (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id d) c) z.1) rfl)
  map_comp f g := by
    ext c ⟨z⟩
    exact congrArg (Quot.mk _) (Prod.ext
      (ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f g) c) z.1) rfl)

/-- The pairing of the diagram and the space into their orbits. -/
def pairing (d : D) : F.obj d ⊗ S ⟶ (diagram G F S).obj d where
  app _ := ↾fun z => Quot.mk _ (z.1, z.2)
  naturality _ _ _ := rfl

/-- The pairing into the orbits is natural. -/
theorem pairing_natural (d d' : D) (f : d ⟶ d') :
    F.map f ▷ S ≫ pairing G F S d' = pairing G F S d ≫ (diagram G F S).map f :=
  rfl

/-- The pairing into the orbits does not change when the group acts on both arguments. -/
theorem pairing_invariant (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj d).obj c)
    (s : S.obj c) : (pairing G F S d).app c (smulApp G (F.obj d) g x, smulApp G S g s) =
      (pairing G F S d).app c (x, s) :=
  (Quot.sound ⟨g, rfl⟩ : Quot.mk (Rel G F S d c) (x, s) = _).symm

variable {G F S} {F' : D ⥤ SSet.{u}} (ι : ∀ d, F.obj d ⊗ S ⟶ F'.obj d)
  (hι : ∀ (d d' : D) (f : d ⟶ d'), F.map f ▷ S ≫ ι d' = ι d ≫ F'.map f)
  (hinv : ∀ (d : D) (c : SimplexCategoryᵒᵖ) (g : G.obj c) (x : (F.obj d).obj c) (s : S.obj c),
    (ι d).app c (smulApp G (F.obj d) g x, smulApp G S g s) = (ι d).app c (x, s))

include hι hinv in
/-- The map out of the orbits given by an invariant natural pairing. -/
def desc : diagram G F S ⟶ F' where
  app d :=
    { app := fun c => ↾(Quot.lift (fun z : (F.obj d).obj c × S.obj c => ((ι d).app c z :
          (F'.obj d).obj c)) fun z w ⟨g, hg⟩ => by
        subst hg
        exact (hinv d c g z.1 z.2).symm)
      naturality := fun c c' θ => by
        ext ⟨z⟩
        exact NatTrans.naturality_apply (ι d) θ z }
  naturality d d' f := by
    ext c ⟨z⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hι d d' f) c) z

variable (G F S) (C : D ⥤ SSet.{u})

/-- A coherent transformation out of the orbits, as equivariant maps to the coherent
transformations out of the diagram. -/
def toEquivariant :
    letI := coherentNat.modObj G F C
    coherentNat (diagram G F S) C ⟶ (equivariantHom G S (coherentNat F C)).toSSet :=
  letI := coherentNat.modObj G F C
  equivariantHom.curry G (coherentNat.pair (pairing G F S) (pairing_natural G F S) C)
    (coherentNat.pair_smulApp G (pairing G F S) (pairing_natural G F S)
      (pairing_invariant G F S) C)

section Inverse

variable {G F S C}

omit [∀ d, ModObj G (F.obj d)] [ModObj G S] in
/-- The translate of a family is read at a simplex by acting on the first coordinate with the
inverse of the parameter. -/
theorem translate_app [∀ d, ModObj G (F.obj d)] {K : SSet.{u}} (γ : K ⟶ G)
    (φ : CoherentFamily F C K) {m : ℕ} (σ : ComposableArrows D m) (c : SimplexCategoryᵒᵖ)
    (z : (F.obj σ.left ⊗ Δ[m] ⊗ K).obj c) :
    (φ.translate G γ m σ).app c z =
      (φ m σ).app c (smulApp G (F.obj σ.left) (invApp G (γ.app c z.2.2)) z.1, z.2) :=
  rfl

/-- A simplex of the source of the map of a family on a chain, from its three coordinates. -/
abbrev triple {K : SSet.{u}} {m : ℕ} {σ : ComposableArrows D m} {c : SimplexCategoryᵒᵖ}
    (x : (F.obj σ.left).obj c) (t : (Δ[m] : SSet.{u}).obj c) (k : K.obj c) :
    (F.obj σ.left ⊗ Δ[m] ⊗ K).obj c :=
  (x, t, k)

/-- A simplex, read as a map from the standard simplex, takes the generic simplex to itself. -/
theorem yonedaEquiv_symm_generic {P : SSet.{u}} {c : SimplexCategoryᵒᵖ} (g : P.obj c) :
    (SSet.yonedaEquiv.symm g).app c (idSimplex c) = g := by
  refine (Eq.trans ?_ (Functor.map_id_apply P c g))
  rfl

variable {q : SimplexCategoryᵒᵖ}
  (a : letI := coherentNat.modObj G F C
    (equivariantHom G S (coherentNat F C)).toSSet.obj q)

/-- The transformations that a simplex of equivariant maps assigns to the simplices of `S`. -/
abbrev valueAt (c : SimplexCategoryᵒᵖ) (u : (SSet.stdSimplex.obj q.unop : SSet.{u}).obj c)
    (s : S.obj c) : (coherentNat F C).obj c :=
  a.1.app c (SSet.stdSimplex.objEquiv u).op s

/-- The value of the family of a simplex of equivariant maps on a representative of an orbit. -/
abbrev familyValue {m : ℕ} (σ : ComposableArrows D m) (c : SimplexCategoryᵒᵖ)
    (x : (F.obj σ.left).obj c) (s : S.obj c) (t : (Δ[m] : SSet.{u}).obj c)
    (u : (SSet.stdSimplex.obj q.unop : SSet.{u}).obj c) : (C.obj σ.right).obj c :=
  ((valueAt a c u s).1 m σ).app c (triple x t (idSimplex c))

/-- The value does not depend on the representative. -/
theorem familyValue_smul {m : ℕ} (σ : ComposableArrows D m) (c : SimplexCategoryᵒᵖ)
    (g : G.obj c) (x : (F.obj σ.left).obj c) (s : S.obj c) (t : (Δ[m] : SSet.{u}).obj c)
    (u : (SSet.stdSimplex.obj q.unop : SSet.{u}).obj c) :
    familyValue a σ c (smulApp G (F.obj σ.left) g x) (smulApp G S g s) t u =
      familyValue a σ c x s t u := by
  let _ := coherentNat.modObj G F C
  have h : (valueAt a c u (smulApp G S g s)).1 =
      (valueAt a c u s).1.translate G (SSet.yonedaEquiv.symm g) :=
    congrArg Subtype.val (a.2 c (SSet.stdSimplex.objEquiv u).op g s)
  unfold familyValue
  refine (congrArg (fun φ : CoherentFamily F C (SSet.stdSimplex.obj c.unop) =>
    (φ m σ).app c (triple (smulApp G (F.obj σ.left) g x) t (idSimplex c))) h).trans ?_
  refine (translate_app _ _ σ c _).trans ?_
  refine congrArg (((valueAt a c u s).1 m σ).app c) (Prod.ext ?_ rfl)
  show smulApp G (F.obj σ.left) (invApp G ((SSet.yonedaEquiv.symm g).app c (idSimplex c))) _ = x
  rw [yonedaEquiv_symm_generic, ← mulApp_smulApp, invApp_mulApp, oneApp_smulApp]

/-- The value is natural in the dimension. -/
theorem familyValue_map {m : ℕ} (σ : ComposableArrows D m) {c c' : SimplexCategoryᵒᵖ}
    (θ : c ⟶ c') (x : (F.obj σ.left).obj c) (s : S.obj c) (t : (Δ[m] : SSet.{u}).obj c)
    (u : (SSet.stdSimplex.obj q.unop : SSet.{u}).obj c) :
    familyValue a σ c' ((F.obj σ.left).map θ x) (S.map θ s) ((Δ[m] : SSet.{u}).map θ t)
        ((SSet.stdSimplex.obj q.unop : SSet.{u}).map θ u) =
      (C.obj σ.right).map θ (familyValue a σ c x s t u) := by
  have h : valueAt a c' ((SSet.stdSimplex.obj q.unop : SSet.{u}).map θ u) (S.map θ s) =
      (coherentNat F C).map θ (valueAt a c u s) :=
    ConcreteCategory.congr_hom (a.1.naturality θ (SSet.stdSimplex.objEquiv u).op) s
  unfold familyValue
  rw [h]
  refine Eq.trans ?_ (NatTrans.naturality_apply ((valueAt a c u s).1 m σ) θ
    (triple x t (idSimplex c)))
  refine congrArg (((valueAt a c u s).1 m σ).app c') (Prod.ext rfl (Prod.ext rfl ?_))
  apply SSet.stdSimplex.objEquiv.injective
  exact (Category.id_comp θ.unop).trans (Category.comp_id θ.unop).symm

/-- The family out of the orbits of a simplex of equivariant maps. -/
def family : CoherentFamily (diagram G F S) C (SSet.stdSimplex.obj q.unop) := fun m σ =>
  { app := fun c => ↾fun z => Quot.lift (fun w => familyValue a σ c w.1 w.2 z.2.1 z.2.2)
        (fun v w ⟨g, hg⟩ => by
          subst hg
          exact (familyValue_smul a σ c g v.1 v.2 z.2.1 z.2.2).symm) z.1
    naturality := fun c c' θ => by
      ext ⟨⟨w⟩, t, u⟩
      exact familyValue_map a σ θ w.1 w.2 t u }

/-- The family out of the orbits is coherent. -/
theorem family_isCoherent : (family a).IsCoherent := by
  intro k m θ σ
  ext c ⟨⟨w⟩, t, u⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app ((valueAt a c u w.2).2 k m θ σ) c)
    (show (F.obj σ.left ⊗ Δ[k] ⊗ SSet.stdSimplex.obj c.unop).obj c from (w.1, t, idSimplex c))

/-- Coherent transformations out of the orbits are the equivariant maps to the coherent
transformations out of the diagram. -/
theorem isIso_toEquivariant : IsIso (toEquivariant G F S C) := by
  let _ := coherentNat.modObj G F C
  have : ∀ q, IsIso ((toEquivariant G F S C).app q) := fun q => by
    refine (isIso_iff_bijective _).2 ⟨fun ψ ψ' h => Subtype.ext ?_,
      fun a => ⟨⟨family a, family_isCoherent a⟩, ?_⟩⟩
    · funext m σ
      ext c ⟨⟨w⟩, t, v⟩
      have e : ∀ φ : (coherentNat (diagram G F S) C).obj q,
          (φ.1 m σ).app c (Quot.mk _ w, t, v) =
            ((((toEquivariant G F S C).app q φ).1.app c (SSet.stdSimplex.objEquiv v).op
              w.2).1 m σ).app c (w.1, t, idSimplex c) := fun φ => by
        show _ = (φ.1 m σ).app c (Quot.mk (Rel G F S σ.left c) (w.1,
          (SSet.yonedaEquiv.symm w.2).app c (idSimplex c)), t,
          (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv v).op.unop).app c (idSimplex c))
        refine congrArg ((φ.1 m σ).app c) ?_
        symm
        refine Prod.ext ?_ (Prod.ext rfl ?_)
        · exact congrArg (fun s => Quot.mk (Rel G F S σ.left c) (w.1, s))
            (yonedaEquiv_symm_generic w.2)
        · exact SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv v))
      exact (e ψ).trans ((congrArg (fun f : (equivariantHom G S (coherentNat F C)).toSSet.obj q =>
        ((f.1.app c (SSet.stdSimplex.objEquiv v).op w.2).1 m σ).app c
          (w.1, t, idSimplex c)) h).trans
          (e ψ').symm)
    · refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
      ext s
      refine Subtype.ext (funext fun m => funext fun σ => ?_)
      ext c' ⟨x, t, v⟩
      show familyValue a σ c' x ((SSet.yonedaEquiv.symm s).app c' v) t
          ((SSet.stdSimplex.map b.unop).app c' v) = ((a.1.app c b s).1 m σ).app c' (x, t, v)
      have h : a.1.app c' (b ≫ (SSet.stdSimplex.objEquiv v).op)
            (S.map (SSet.stdSimplex.objEquiv v).op s) =
          (coherentNat F C).map (SSet.stdSimplex.objEquiv v).op (a.1.app c b s) :=
        ConcreteCategory.congr_hom (a.1.naturality (SSet.stdSimplex.objEquiv v).op b) s
      refine (congrArg (fun φ : (coherentNat F C).obj c' => (φ.1 m σ).app c' (x, t, idSimplex c'))
        h).trans ?_
      refine congrArg (((a.1.app c b s).1 m σ).app c') (Prod.ext rfl (Prod.ext rfl ?_))
      apply SSet.stdSimplex.objEquiv.injective
      exact Category.id_comp (SSet.stdSimplex.objEquiv v)
  exact NatIso.isIso_of_isIso_app _

end Inverse

end CobordismLow.PairOrbit
