import Canon.AlgebraicGeometry.Spectral.EllipticCurve.PreorientedSheaf
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.Flat
import Canon.Lemmas.FurtherTheory.StolzTeichner.ProductZero
import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereLoops

/-!
# Tests for the moduli stack of preoriented elliptic curves
-/

namespace ComplementaryLemmas.SpectralScheme

open CategoryTheory Opposite DirectSum FurtherNotions FurtherTheory AlgebraicGeometry EllipticCurve
  PreorientedCurve

variable {A B : CommutativeRingSpectrum} {k : ℤ}
  (x : Additive ((underlyingSpectrum.obj A).homotopyGroup k))

theorem map_homotopyPieceMap_id (a : ⨁ k, HomotopyPiece A.obj k) :
    DirectSum.map (homotopyPieceMap (𝟙 A)) a = a := by
  have : homotopyPieceMap (𝟙 A) = fun k => .id _ :=
    funext fun k => AddMonoidHom.ext (homotopyPieceMap_id k)
  rw [this, DirectSum.map_id]
  rfl

/-- The identity inverts the units and no other elements. -/
theorem isAway_id_iff :
    IsAway (𝟙 A) x ↔ IsUnit (toHomotopyRing A k x) := by
  have h := map_homotopyPieceMap_id (A := A)
  refine ⟨fun hx => h (toHomotopyRing A k x) ▸ hx.1,
    fun hx => ⟨(h _).symm ▸ hx, fun b => ⟨0, b, ?_⟩, fun a ha => ⟨0, ?_⟩⟩⟩
  · rw [h, pow_zero, one_mul]
  · rw [← h a, ha, mul_zero]

variable {x} in
/-- The image of an element that is inverted is a unit. -/
theorem isUnit_of_isAway {φ : A ⟶ B} (h : IsAway φ x) :
    IsUnit (of (HomotopyPiece B.obj) k (homotopyPieceMap φ k (homotopyGroupEquiv A k x))) :=
  (congrArg IsUnit (DirectSum.map_of (homotopyPieceMap φ) k (homotopyGroupEquiv A k x))).mp h.1

/-- A map to a ring spectrum without homotopy inverts the nilpotent elements and no other ones. -/
theorem isAway_iff_isNilpotent (φ : A ⟶ B) (hB : ∀ k, Subsingleton (HomotopyPiece B.obj k)) :
    IsAway φ x ↔ IsNilpotent (toHomotopyRing A k x) := by
  have : Subsingleton (⨁ k, HomotopyPiece B.obj k) :=
    ⟨fun a b => DFinsupp.ext fun k => Subsingleton.elim _ _⟩
  refine ⟨fun hx => ?_, fun ⟨n, hn⟩ => ⟨isUnit_of_subsingleton _,
    fun b => ⟨0, 0, Subsingleton.elim _ _⟩, fun a _ => ⟨n, by rw [hn, zero_mul]⟩⟩⟩
  obtain ⟨n, hn⟩ := hx.2.2 1 (Subsingleton.elim _ _)
  exact ⟨n, (mul_one _).symm.trans hn⟩

/-- The products with the class of the sphere vanish at the base point. -/
theorem map_evalMaps_eq_zero {x : FurtherNotions.homotopyRing.obj ((mapsFrom twoSphere).obj A)}
    {b : Additive ((underlyingSpectrum.obj A).homotopyGroup 2)} (h : IsSphereMultiple x b) :
    FurtherNotions.homotopyRing.map ((evalMaps (L := twoSphere) OnePoint.infty).app A) x = 0 := by
  obtain ⟨n, hn, p, q, rfl, -, h⟩ := h
  refine (HomotopyRing.map_ofLoop _ _ _ p).trans ((congrArg (HomotopyRing.ofLoop _ hn)
    (GenLoop.ext _ _ fun t => ?_)).trans (HomotopyRing.ofLoop_const _ hn))
  have h₀ := h 0 t
  rw [(StableConjugation.cubeToSphere_eq_infty_iff 1 0).2 ⟨0, Or.inl rfl⟩] at h₀
  exact h₀.symm.trans (q.2 _ ⟨Fin.castAdd n 0, Or.inl (Fin.append_left _ _ _)⟩)

end ComplementaryLemmas.SpectralScheme

namespace ComplementaryLemmas.PreorientedCurve

open CategoryTheory Opposite TopologicalSpace DirectSum FurtherNotions FurtherTheory AlgebraicGeometry
  EllipticCurve SpectralScheme

theorem snd_eq_zero_of_map_eq {R : CommRingCat.{0}} (n : ℤ) {U : (Spec (.of (DualNumber R))).Opens}
    (hU : U = ⊤) (t : DualNumber R) (h : (n : Γ(Spec (.of (DualNumber R)), U)) =
      (Spec (.of (DualNumber R))).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso _).inv t)) :
    t.snd = 0 := by
  subst hU
  have key : Function.Injective ((Scheme.ΓSpecIso (.of (DualNumber R))).inv ≫
      (Spec (.of (DualNumber R))).presheaf.map (𝟙 (op ⊤))).hom :=
    (ConcreteCategory.bijective_of_isIso _).1
  obtain rfl : t = n := key (h.symm.trans (map_intCast _ n).symm)
  exact (congrArg TrivSqZeroExt.snd (TrivSqZeroExt.inl_intCast n).symm).trans
    (TrivSqZeroExt.snd_inl _ _)

/-- The constant functions with integral values have differential zero. -/
theorem isDifferential_intCast {R : CommRingCat.{0}} (E : EllipticCurve R) (n : ℤ)
    (g : Γ(E.obj.right.left, ⊤)) (hg : g = n) : IsDifferential E g 0 := fun _ _ t h =>
  (snd_eq_zero_of_map_eq n rfl t ((map_intCast _ n).symm.trans
    ((congrArg _ hg.symm).trans h))).symm

/-- The map `β` sends zero to zero. -/
theorem isBottClass_zero (Y : PreorientedCurve) : IsBottClass Y 0 0 :=
  ⟨⊤, 0, 0, rfl, isDifferential_intCast _ 0 _ ((map_zero _).trans Int.cast_zero.symm),
    (map_zero _).trans (map_zero _).symm, 2, le_rfl, GenLoop.const, GenLoop.const,
    (HomotopyRing.ofLoop_const _ _).symm, (map_zero _).trans ((congrArg (of _ 2)
      (naiveClass_const _ _ _)).trans (map_zero _)).symm,
    fun _ _ => rfl⟩

end ComplementaryLemmas.PreorientedCurve

namespace AlgebraicGeometry.EllipticCurve.PreorientedSheaf

open CategoryTheory Opposite DirectSum FurtherNotions FurtherTheory ComplementaryLemmas SpectralScheme
  PreorientedCurve

variable (S : PreorientedSheaf) (X : EtaleSite.{0})

/-- The ring `π₀O⁰` is the ring of functions on the classical moduli stack. -/
theorem nonempty_piZero_iso :
    Nonempty (FurtherNotions.homotopyRing.obj (base.obj (S.curve.obj X)).unop ≅ X.obj.R) := by
  let e := S.iso.app X
  exact ⟨⟨Total.Hom.ring e.inv, Total.Hom.ring e.hom, congrArg Total.Hom.ring e.hom_inv_id,
    congrArg Total.Hom.ring e.inv_hom_id⟩⟩

/-- The values of the sheaf `O⁰` are unique up to equivalence. -/
theorem nonempty_iso (T : PreorientedSheaf) : Nonempty
    ((equivalences (CostructuredArrow.proj classical X.obj)).Q.obj (.mk (S.iso.hom.app X)) ≅
      (equivalences (CostructuredArrow.proj classical X.obj)).Q.obj (.mk (T.iso.hom.app X))) :=
  ⟨(S.nonempty_isTerminal X).some.uniqueUpToIso (T.nonempty_isTerminal X).some⟩

/-- The image of a generator of `ω` is a unit of `π_*O`. -/
theorem Localization.isUnit (L : S.Localization) (X : IsHodgeFree.FullSubcategory)
    (ℓ : hodge X.obj.obj.E) (h : Function.Bijective (fun r : X.obj.obj.R => r • ℓ)) :
    IsUnit (of (HomotopyPiece (L.sheaf.obj (op X)).obj) 2
      (homotopyPieceMap (L.map.app (op X)) 2 (homotopyGroupEquiv _ 2 (S.beta X.obj ℓ)))) :=
  isUnit_of_isAway (L.isAway_map X ℓ h)

end AlgebraicGeometry.EllipticCurve.PreorientedSheaf
