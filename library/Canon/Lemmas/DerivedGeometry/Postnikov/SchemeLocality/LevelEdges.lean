import Canon.Lemmas.DerivedGeometry.EtaleLift.AnimatedLift
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.DerivedGeometry.FlatDescent.ConerveModel
import Canon.Lemmas.DerivedGeometry.Postnikov.AtlasMembers
import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.IdempotentSplitting
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges

/-!
# Edges of animated algebras of maps of connective algebras on `π₀`

The edge of a map of connective algebras is flat when the map is, and on `π₀` it is the map on
`H₀`.  So it splits off an idempotent or is a homeomorphism on spectra when the map on `H₀` does
or is.  Splitting off an idempotent is stable under pushouts of rings.

## Main results

* `DerivedGeometry.resolvedPiZero`: `H₀` as `π₀` of the animated algebra.
* `DerivedGeometry.isFlat_resolutionEdge`, `DerivedGeometry.splitsOff_resolutionEdge`,
  `DerivedGeometry.isHomeomorph_comap_pointMap`: the edges.
* `DerivedGeometry.splitsOff_of_isPushout`: pushouts.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat CommDGAlgCat
open SSet (Edge)

noncomputable section

namespace DerivedGeometry

/-- **Splitting off an idempotent is stable under pushouts.** -/
theorem splitsOff_of_isPushout {S P T Q : CommRingCat.{u}} {u : S ⟶ P} {b : S ⟶ T} {f : P ⟶ Q}
    {u' : T ⟶ Q} (h : IsPushout u b f u') {e : S} (he : IsIdempotentElem e)
    (hb : SplitsOff b.hom e) : SplitsOff f.hom (u.hom e) := by
  obtain ⟨hs, h₁, hz⟩ := hb
  let I : Ideal P := Ideal.span {1 - u.hom e}
  have hker : RingHom.ker b.hom ≤ RingHom.ker ((Ideal.Quotient.mk I).comp u.hom) := fun x hx => by
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨u.hom x, ?_⟩)
    rw [mul_sub, mul_one, ← map_mul, mul_comm, hz x hx, map_zero, sub_zero]
  let θ : T ⟶ CommRingCat.of (P ⧸ I) :=
    CommRingCat.ofHom (b.hom.liftOfSurjective hs ⟨_, hker⟩)
  have hw : u ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) = b ≫ θ :=
    CommRingCat.hom_ext (b.hom.liftOfSurjective_comp hs ⟨_, hker⟩).symm
  let ρ := h.desc (CommRingCat.ofHom (Ideal.Quotient.mk I)) θ hw
  have hfe : f.hom (u.hom e) = 1 := by
    rw [show f.hom (u.hom e) = u'.hom (b.hom e) from ConcreteCategory.congr_hom h.w e, h₁, map_one]
  have hI : I ≤ RingHom.ker f.hom := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one,
      hfe, sub_self]
  let σ : CommRingCat.of (P ⧸ I) ⟶ Q :=
    CommRingCat.ofHom (Ideal.Quotient.lift I f.hom fun a ha => hI ha)
  have hρσ : ρ ≫ σ = 𝟙 Q := by
    refine h.hom_ext ?_ ?_
    · rw [h.inl_desc_assoc, Category.comp_id]
      rfl
    · rw [h.inr_desc_assoc, Category.comp_id]
      refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
      obtain ⟨x, rfl⟩ := hs y
      show σ.hom (θ.hom (b.hom x)) = u'.hom (b.hom x)
      rw [show θ.hom (b.hom x) = Ideal.Quotient.mk I (u.hom x) from
        (ConcreteCategory.congr_hom hw x).symm]
      exact ConcreteCategory.congr_hom h.w x
  refine ⟨fun y => ?_, hfe, fun x hx => ?_⟩
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (ρ.hom y)
    exact ⟨x, (congrArg σ.hom hx).trans (ConcreteCategory.congr_hom hρσ y)⟩
  · have hρ : Ideal.Quotient.mk I x = ρ.hom (f.hom x) :=
      (ConcreteCategory.congr_hom (h.inl_desc (CommRingCat.ofHom (Ideal.Quotient.mk I)) θ hw)
        x).symm
    rw [hx, map_zero] at hρ
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hρ)
    rw [← hc, mul_left_comm, mul_sub, mul_one, he.map u.hom, sub_self, mul_zero]

/-- Splitting off read through isomorphisms of the two rings. -/
theorem SplitsOff.map_equiv {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {h : A →+* B} {g : C →+* D} (a : A ≃+* C) (b : B ≃+* D) (w : ∀ x, g (a x) = b (h x)) {e : A}
    (he : SplitsOff h e) : SplitsOff g (a e) := by
  refine SplitsOff.of_equiv a.symm b (fun x => ?_) (by rwa [RingEquiv.symm_apply_apply])
  rw [← w, RingEquiv.apply_symm_apply]

/-- A map that is one homeomorphic on spectra up to isomorphisms is one. -/
theorem isHomeomorph_comap_of_equiv {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] {h : A →+* B} {g : C →+* D} (a : A ≃+* C) (b : B ≃+* D)
    (w : ∀ x, g (a x) = b (h x)) (hh : IsHomeomorph (PrimeSpectrum.comap h)) :
    IsHomeomorph (PrimeSpectrum.comap g) := by
  have e : g = b.toRingHom.comp (h.comp a.symm.toRingHom) := RingHom.ext fun x => by
    rw [RingHom.comp_apply, RingHom.comp_apply]
    exact (congrArg g (a.apply_symm_apply x).symm).trans (w _)
  rw [e, PrimeSpectrum.comap_comp, PrimeSpectrum.comap_comp]
  exact ((PrimeSpectrum.homeomorphOfRingEquiv a).isHomeomorph.comp hh).comp
    (PrimeSpectrum.homeomorphOfRingEquiv b.symm).isHomeomorph

/-- On `π₀` the pushforward along an edge is the map of its image. -/
theorem splitsOff_pointMap {k : Type u} [CommRing k] {B X : SSet.{u + 1}}
    (π : B ⟶ nerve (CommAlgCat.{u} k)) (p : X ⟶ B) {x y : X _⦋0⦌} (d : Edge x y) {A : Type u}
    [CommRing A] (a : A ≃+* (nerveEquiv (C := CommAlgCat.{u} k) (π.app _ (p.app _ x)) :
      CommAlgCat.{u} k)) :
    ∃ a' : A ≃+* pointRing π p x, (∀ e, a' e = a e) ∧ ∀ e,
      SplitsOff (nerve.homEquiv ((d.map p).map π)).hom.toRingHom (a e) →
        SplitsOff (pointMap π p d).hom.toRingHom (a' e) :=
  ⟨a, fun _ => rfl, fun _ h => h⟩

variable {k : Type u} [CommRing k] [Algebra ℚ k] {P P' : CommDGAlgCat.{u} k}

/-- `H₀` of a connective algebra as `π₀` of its animated algebra. -/
def resolvedPiZero (hP : ∀ i < 0, P.obj.deg i = ⊥) :
    P.homologyZero ≃+*
      (nerveEquiv (C := CommAlgCat.{u} k) ((animatedAlgebras.piZero k).app _
        ((toAnimated k).app _ (algebraVertex (resolvedAlgebra P)))) : CommAlgCat.{u} k) :=
  (RingEquiv.ofBijective _ (bijective_homologyZeroMap_resolutionProj hP)).symm.trans
    (animatedAlgebras.vertexPiZeroEquiv (resolvedAlgebra P))

variable (hP : ∀ i < 0, P.obj.deg i = ⊥) (hP' : ∀ i < 0, P'.obj.deg i = ⊥) (f : P ⟶ P')

include hP hP' in
/-- `H₀` of the resolution of a map is that of the map. -/
theorem homologyZeroMap_resolutionMap_symm (x : P.homologyZero) :
    homologyZeroMap (resolutionMap f)
        ((RingEquiv.ofBijective _ (bijective_homologyZeroMap_resolutionProj hP)).symm x) =
      (RingEquiv.ofBijective _ (bijective_homologyZeroMap_resolutionProj hP')).symm
        (homologyZeroMap f x) := by
  obtain ⟨y, rfl⟩ := (RingEquiv.ofBijective _
    (bijective_homologyZeroMap_resolutionProj hP)).surjective x
  rw [RingEquiv.symm_apply_apply]
  exact (RingEquiv.eq_symm_apply _).2 (RingHom.congr_fun ((homologyZeroMap_comp _ _).symm.trans
    ((congrArg homologyZeroMap (resolutionMap_proj f)).trans (homologyZeroMap_comp _ _))) y)

/-- On `π₀` the edge of a map of semifree algebras splits off what the map on `H₀` does, read
through identifications of the two `H₀`. -/
theorem splitsOff_algebraEdge_of_equiv {R E : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (F : R.1 ⟶ E.1) {A B : Type u} [CommRing A] [CommRing B] {h : A →+* B}
    (a : A ≃+* R.1.homologyZero) (b : B ≃+* E.1.homologyZero)
    (w : ∀ x, homologyZeroMap F (a x) = b (h x)) {e : A} (he : SplitsOff h e) :
    SplitsOff (nerve.homEquiv (((algebraEdge F).map (toAnimated k)).map
      (animatedAlgebras.piZero k))).hom.toRingHom
      (a.trans (animatedAlgebras.vertexPiZeroEquiv R) e) :=
  SplitsOff.map_equiv (a.trans (animatedAlgebras.vertexPiZeroEquiv R))
    (b.trans (animatedAlgebras.vertexPiZeroEquiv E)) (fun x => by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ← w]
      exact animatedAlgebras.homEquiv_algebraEdge_toAnimated F (a x)) he

/-- On `π₀` the edge of a map of semifree algebras is a homeomorphism on spectra when the map on
`H₀` is, read through identifications of the two `H₀`. -/
theorem isHomeomorph_comap_algebraEdge {R E : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (F : R.1 ⟶ E.1) {A B : Type u} [CommRing A] [CommRing B] {h : A →+* B}
    (a : A ≃+* R.1.homologyZero) (b : B ≃+* E.1.homologyZero)
    (w : ∀ x, homologyZeroMap F (a x) = b (h x)) (hh : IsHomeomorph (PrimeSpectrum.comap h)) :
    IsHomeomorph (PrimeSpectrum.comap (nerve.homEquiv (((algebraEdge F).map (toAnimated k)).map
      (animatedAlgebras.piZero k))).hom.toRingHom) :=
  isHomeomorph_comap_of_equiv (a.trans (animatedAlgebras.vertexPiZeroEquiv R))
    (b.trans (animatedAlgebras.vertexPiZeroEquiv E)) (fun x => by
      rw [RingEquiv.trans_apply, RingEquiv.trans_apply, ← w]
      exact animatedAlgebras.homEquiv_algebraEdge_toAnimated F (a x)) hh

include hP' in
/-- The edge of a map splits off an idempotent when the map on `H₀` does. -/
theorem splitsOff_resolutionEdge {e : P.homologyZero}
    (h : SplitsOff (C := P.homologyZero) (C' := P'.homologyZero) (homologyZeroMap f) e) :
    SplitsOff (nerve.homEquiv (((algebraEdge (R := resolvedAlgebra P) (S := resolvedAlgebra P')
        (resolutionMap f)).map (toAnimated k)).map (animatedAlgebras.piZero k))).hom.toRingHom
      (resolvedPiZero hP e) :=
  splitsOff_algebraEdge_of_equiv (R := resolvedAlgebra P) (E := resolvedAlgebra P')
    (resolutionMap f) _ _ (homologyZeroMap_resolutionMap_symm hP hP' f) h

include hP hP' in
/-- **The edge of a flat map is flat.** -/
theorem isFlat_resolutionEdge (hf : IsFlatMap f) :
    animatedAlgebras.IsFlat (resolutionEdge f).edge := by
  refine (isFlat_toAnimated_iff _).2 ?_
  refine (congrArg IsFlatMap (simplexMap_algebraEdge (R := resolvedAlgebra P)
    (S := resolvedAlgebra P') (resolutionMap f))).mpr ?_
  refine IsFlatMap.of_comp_bijective (isHomologyBijective_resolutionProj hP') ?_
  refine (congrArg IsFlatMap (resolutionMap_proj f)).mpr ?_
  exact IsFlatMap.comp (isFlatMap_of_isHomologyBijective (isHomologyBijective_resolutionProj hP)) hf

/-- A map homeomorphic on spectra of `H₀` is one on spectra of `π₀` at a point. -/
theorem isHomeomorph_comap_pointMap {W : Over (animatedAlgebras k : SSet.{u + 1})}
    {x y : W.left _⦋0⦌} (d : Edge x y) (hd : W.hom.app _ d.edge = (resolutionEdge f).edge)
    (hP : ∀ i < 0, P.obj.deg i = ⊥) (hP' : ∀ i < 0, P'.obj.deg i = ⊥)
    (hf : IsHomeomorph (PrimeSpectrum.comap (homologyZeroMap f))) :
    IsHomeomorph (PrimeSpectrum.comap
      (pointMap (animatedAlgebras.piZero k) W.hom d).hom.toRingHom) := by
  suffices ∀ {s t : (animatedAlgebras k) _⦋0⦌} (e : Edge s t),
      e.edge = (resolutionEdge f).edge → IsHomeomorph (PrimeSpectrum.comap
        (nerve.homEquiv (e.map (animatedAlgebras.piZero k))).hom.toRingHom) from
      this (d.map W.hom) hd
  intro s t e he
  obtain rfl : s = (toAnimated k).app _ (algebraVertex (resolvedAlgebra P)) :=
    e.src_eq.symm.trans ((congrArg ((animatedAlgebras k).δ 1) he).trans (resolutionEdge f).src_eq)
  obtain rfl : t = (toAnimated k).app _ (algebraVertex (resolvedAlgebra P')) :=
    e.tgt_eq.symm.trans ((congrArg ((animatedAlgebras k).δ 0) he).trans (resolutionEdge f).tgt_eq)
  obtain rfl : e = (algebraEdge (R := resolvedAlgebra P) (S := resolvedAlgebra P')
    (resolutionMap f)).map (toAnimated k) := SSet.Edge.ext he
  exact isHomeomorph_comap_algebraEdge (R := resolvedAlgebra P) (E := resolvedAlgebra P')
    (resolutionMap f) _ _ (homologyZeroMap_resolutionMap_symm hP hP' f) hf

/-- **`H₀` at a point over a connective algebra**, compatibly with the maps out of it that split
off an idempotent. -/
theorem exists_piZeroEquiv (hP : ∀ i < 0, P.obj.deg i = ⊥) {s : (animatedAlgebras k) _⦋0⦌}
    (hs : s = resolvedPoint P) :
    ∃ a : P.homologyZero ≃+*
        (nerveEquiv (C := CommAlgCat.{u} k) ((animatedAlgebras.piZero k).app _ s) :
          CommAlgCat.{u} k),
      ∀ {Q : CommDGAlgCat.{u} k} (g : P ⟶ Q), (∀ i < 0, Q.obj.deg i = ⊥) →
        ∀ {t : (animatedAlgebras k) _⦋0⦌} (d : Edge s t), d.edge = (resolutionEdge g).edge →
          ∀ {e : P.homologyZero},
            SplitsOff (C := P.homologyZero) (C' := Q.homologyZero) (homologyZeroMap g) e →
              SplitsOff (nerve.homEquiv (d.map (animatedAlgebras.piZero k))).hom.toRingHom
                (a e) := by
  obtain rfl : s = (toAnimated k).app _ (algebraVertex (resolvedAlgebra P)) := hs
  refine ⟨resolvedPiZero hP, fun {Q} g hQ {t} d hd {e} he => ?_⟩
  obtain rfl : t = (toAnimated k).app _ (algebraVertex (resolvedAlgebra Q)) :=
    d.tgt_eq.symm.trans ((congrArg ((animatedAlgebras k).δ 0) hd).trans (resolutionEdge g).tgt_eq)
  obtain rfl : d = (algebraEdge (R := resolvedAlgebra P) (S := resolvedAlgebra Q)
    (resolutionMap g)).map (toAnimated k) := SSet.Edge.ext hd
  exact splitsOff_resolutionEdge hP hQ g he

/-- `H₀` at a point of a left fibration over a connective algebra, compatibly with the
pushforwards along maps out of it that split off an idempotent. -/
theorem exists_pointRingEquiv {W : Over (animatedAlgebras k : SSet.{u + 1})}
    (hP : ∀ i < 0, P.obj.deg i = ⊥) {x : W.left _⦋0⦌}
    (hx : W.hom.app (op ⦋0⦌) x = resolvedPoint P) :
    ∃ a : P.homologyZero ≃+* pointRing (animatedAlgebras.piZero k) W.hom x,
      ∀ {Q : CommDGAlgCat.{u} k} (g : P ⟶ Q), (∀ i < 0, Q.obj.deg i = ⊥) →
        ∀ {y : W.left _⦋0⦌} (d : Edge x y), W.hom.app _ d.edge = (resolutionEdge g).edge →
          ∀ {e : P.homologyZero},
            SplitsOff (C := P.homologyZero) (C' := Q.homologyZero) (homologyZeroMap g) e →
              SplitsOff (C := pointRing (animatedAlgebras.piZero k) W.hom x)
                (C' := pointRing (animatedAlgebras.piZero k) W.hom y)
                (pointMap (animatedAlgebras.piZero k) W.hom d).hom.toRingHom (a e) := by
  obtain ⟨a, ha⟩ := exists_piZeroEquiv hP hx
  obtain ⟨a', ha', -⟩ := splitsOff_pointMap (animatedAlgebras.piZero k) W.hom (Edge.id x) a
  refine ⟨a', fun g hQ _ d hd e he => ?_⟩
  obtain ⟨a'', ha'', h⟩ := splitsOff_pointMap (animatedAlgebras.piZero k) W.hom d a
  exact ((ha' e).trans (ha'' e).symm) ▸ h e (ha g hQ (d.map W.hom) hd he)

end DerivedGeometry

end
