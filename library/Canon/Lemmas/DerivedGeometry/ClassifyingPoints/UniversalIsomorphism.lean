import Canon.Lemmas.ClassicalLanglands.BunG.Isom.Chart
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.Torsors

/-!
# Universal isomorphisms of torsors

The isomorphisms of two torsors under an affine group over one base form an affine scheme over it,
and over this scheme the two torsors are isomorphic in a universal way.

## Main results

* `DerivedGeometry.LocallyTrivialTorsor.exists_universalPair`: the universal pair of maps from two
  torsors over one base.
* `DerivedGeometry.LocallyTrivialTorsor.exists_universalArrow`: the universal map from a torsor to
  those that receive a map from a given torsor over the ground field.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra Limits

namespace DerivedGeometry.LocallyTrivialTorsor

open AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Morphisms of torsors are equal when their maps of functions are. -/
theorem hom_ext_of_toAlgHom {V W : LocallyTrivialTorsor k H} {f g : V ⟶ W}
    (h : f.map.toAlgHom = g.map.toAlgHom) : f = g := by
  refine Hom.ext (CommAlgCat.hom_ext (AlgHom.ext fun b => W.torsor.injective_algebraMap ?_)) h
  exact (f.map.map_algebraMap b).symm.trans
    ((DFunLike.congr_fun h (algebraMap V.base V.torsor.A b)).trans (g.map.map_algebraMap b))

/-- The functions on the scheme of isomorphisms of two torsors, over their base. -/
abbrev isomHom {B : CommAlgCat.{u} k} (P Q : AffineTorsor k H B) :
    B ⟶ CommAlgCat.of k (isom P Q) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (isom P Q))

/-- **The universal isomorphism of two torsors** over one base lives over the scheme of their
isomorphisms: a pair of maps to one torsor over one map of bases factors uniquely through it. -/
theorem exists_universalPair {B : CommAlgCat.{u} k} {P Q : AffineTorsor k H B}
    (hP : P.IsLocallyTrivial) (hQ : Q.IsLocallyTrivial) {S : CommAlgCat.{u} k}
    (i : CommAlgCat.of k (isom P Q) ≅ S) :
    ∃ (V : LocallyTrivialTorsor k H) (u : ⟨B, P, hP⟩ ⟶ V) (v : ⟨B, Q, hQ⟩ ⟶ V), u.base = v.base ∧
      ComposableArrows.mk₁ u.base = ComposableArrows.mk₁ (isomHom P Q ≫ i.hom) ∧
        ∀ {V' : LocallyTrivialTorsor k H} (u' : ⟨B, P, hP⟩ ⟶ V') (v' : ⟨B, Q, hQ⟩ ⟶ V'),
          u'.base = v'.base → ∃! h : V ⟶ V', u ≫ h = u' ∧ v ≫ h = v' := by
  let φ : B ⟶ S := isomHom P Q ≫ i.hom
  let u : AffineTorsor.Hom φ.hom P (P.baseChange φ.hom) := P.baseChangeHom φ.hom
  obtain ⟨v, hv⟩ := exists_hom_of_point u i.hom.hom fun _ => rfl
  refine ⟨⟨S, P.baseChange φ.hom, hP.of_hom u⟩, ⟨φ, u⟩, ⟨φ, v⟩, rfl, rfl, ?_⟩
  rintro V' ⟨f, h⟩ ⟨f', h'⟩ rfl
  obtain ⟨χ, hχ, -⟩ := existsUnique_point h h'
  let g : S ⟶ V'.base := i.inv ≫ CommAlgCat.ofHom χ
  have hg (b : isom P Q) : g.hom (i.hom.hom b) = χ b :=
    congrArg χ (ConcreteCategory.congr_hom i.hom_inv_id b)
  have hf (b : B) : f.hom b = g.hom (φ.hom b) :=
    ((hg _).trans (point_algebraMap h h' hχ b)).symm
  obtain ⟨e, he, -⟩ := u.existsUnique_extend hf h
  have hev : e.comp v hf = h' := by
    refine Hom.eq_of_point_eq (h := h) fun b => ?_
    rw [← hχ, ← hg]
    exact (point_comp hv e he.symm rfl b).symm
  refine ⟨⟨g, e⟩, ⟨hom_ext_of_toAlgHom he, hom_ext_of_toAlgHom (congrArg Hom.toAlgHom hev)⟩, ?_⟩
  rintro ⟨g', e'⟩ ⟨hu', hv'⟩
  replace hu' : e'.toAlgHom.comp u.toAlgHom = h.toAlgHom := congrArg (fun m => m.map.toAlgHom) hu'
  replace hv' : e'.toAlgHom.comp v.toAlgHom = h'.toAlgHom := congrArg (fun m => m.map.toAlgHom) hv'
  obtain rfl : g' = g := by
    refine (cancel_epi i.hom).1 (CommAlgCat.hom_ext (AlgHom.ext fun b => ?_))
    refine V'.torsor.injective_algebraMap (Eq.trans ?_ (congrArg _ (hg b).symm))
    exact (point_comp hv e' hu'.symm hv'.symm b).trans (hχ b).symm
  exact hom_ext_of_toAlgHom (congrArg Hom.toAlgHom (u.extend_unique (hu'.trans he.symm)))

/-- **The universal map to the torsors under a given one.**  Let `O` be a torsor over an initial
algebra.  A torsor `V` has a universal map to a torsor with a map from `O`; it lives over the scheme
of isomorphisms of `V` with the base change of `O`. -/
theorem exists_universalArrow {O : LocallyTrivialTorsor k H} (hO : IsInitial O.base)
    (V : LocallyTrivialTorsor k H) {S : CommAlgCat.{u} k}
    (i : CommAlgCat.of k (isom V.torsor (O.torsor.baseChange (hO.to V.base).hom)) ≅ S) :
    ∃ (W : Under O) (m : V ⟶ W.right),
      ComposableArrows.mk₁ m.base = ComposableArrows.mk₁ (isomHom _ _ ≫ i.hom) ∧
        ∀ {W' : Under O} (m' : V ⟶ W'.right), ∃! h : W ⟶ W', m ≫ h.right = m' := by
  let o := O.torsor.baseChangeHom (hO.to V.base).hom
  let T : LocallyTrivialTorsor k H := ⟨V.base, _, O.isLocallyTrivial.of_hom o⟩
  let t : O ⟶ T := ⟨hO.to V.base, o⟩
  obtain ⟨W, u, v, huv, hu, hW⟩ := exists_universalPair V.isLocallyTrivial T.isLocallyTrivial i
  refine ⟨Under.mk (t ≫ v), u, hu, fun {W'} m' => ?_⟩
  have hext {w w' : T ⟶ W'.right} (hb : w.base = w'.base) (h : t ≫ w = t ≫ w') : w = w' := by
    obtain ⟨b, f⟩ := w
    obtain ⟨b', f'⟩ := w'
    obtain rfl : b = b' := hb
    exact congrArg _ (o.extend_unique (congrArg (fun m => m.map.toAlgHom) h))
  let q : O ⟶ W'.right := W'.hom
  obtain ⟨e, he, -⟩ := o.existsUnique_extend (χ := m'.base.hom) (χ' := q.base.hom)
    (fun b => ConcreteCategory.congr_hom (hO.hom_ext q.base (hO.to V.base ≫ m'.base)) b) q.map
  let v' : T ⟶ W'.right := ⟨m'.base, e⟩
  have hv' : t ≫ v' = q := hom_ext_of_toAlgHom he
  obtain ⟨h, ⟨hm, hv⟩, hh⟩ := hW m' v' rfl
  refine ⟨Under.homMk h (by exact (Category.assoc t v h).trans ((congrArg _ hv).trans hv')), hm,
    fun h' hh' => Under.UnderMorphism.ext (hh _ ⟨hh', hext ?_ ?_⟩)⟩
  · exact (congrArg (· ≫ h'.right.base) huv.symm).trans (congrArg Hom.base hh')
  · exact (Category.assoc t v h'.right).symm.trans ((Under.w h').trans hv'.symm)

end DerivedGeometry.LocallyTrivialTorsor
