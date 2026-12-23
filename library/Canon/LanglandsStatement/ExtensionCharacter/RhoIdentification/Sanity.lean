import Canon.LanglandsStatement.ExtensionCharacter.RhoIdentification
import Canon.LanglandsStatement.RhoTorsor
import Canon.Lemmas.ClassicalLanglands.CanonicalBundle.Line
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedSystems
import Canon.Lemmas.LanglandsSatake.GLTwoReductive
import Canon.Lemmas.LanglandsStatement.GLTwoRootCoordinateUnique
import Canon.Lemmas.LanglandsStatement.Whittaker.BundleLineMaps
import Canon.Lemmas.LanglandsStatement.Whittaker.IdentificationChoice
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoIdentificationLine
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoRestriction
import Canon.Lemmas.SatakeTheory.TorusTorsors.Characters
import Canon.Lemmas.SatakeTheory.TorusTorsors.Frames
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Tests of the identifications of a torus bundle with `ρ(ω)`

* A torus bundle can be identified with `ρ(ω)` exactly if it is the push-out of a square root of `ω`
  along the sum of the positive coroots: its line at every character is a power of the root.
* Over an open of the curve it can be identified with the restriction of `ρ(ω)` exactly if it is
  isomorphic to this restriction; near every point the trivial torus bundle is.
* The bundle of the square root is unique up to exactly one isomorphism that keeps the root, and
  with it the torus bundle `ρ(ω)`: the choice of the first is harmless.
* An identification amounts to a map from the bundle of the square root that is equivariant along
  `2ρ`.
* An identification gives exactly one isomorphism of the line of each simple root with `ω`; it takes
  the product of two sections of the square root to their tensor product.
* On the projective line `GL₂` has such a bundle, and a bundle whose root has the trivial line
  cannot be identified with `ρ(ω)`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra LanglandsTheory.BunPicard SatakeTheory
open AlgebraicGeometry.Scheme.Modules (app_sectionRes sectionRes structureModule tensorObj)

namespace LanglandsStatement.RhoIdentificationSanity

open scoped MonObj in
/-- A section of a torsor over `U` makes the torsor trivial there. -/
theorem nonempty_trivial_iso {B : Scheme.{u}} {G C U : Over B} [GrpObj G] [Flat G.hom]
    [LocallyOfFinitePresentation G.hom] (E : SchemeTorsor G C) {f : U ⟶ C} {σ : U ⟶ E.tot}
    (hσ : σ ≫ E.proj = f) : Nonempty (SchemeTorsor.trivial G U ≅ E.pullback f) := by
  let h : U ⊗ G ⟶ E.tot := lift (fst U G ≫ σ) (snd U G) ≫ E.act
  have hw : h ≫ E.proj = fst U G ≫ f := by simp [h, E.act_proj, hσ]
  have ha : (SchemeTorsor.trivial G U).act ≫ h = lift (fst _ G ≫ h) (snd _ G) ≫ E.act := by
    change lift (fst (U ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫ h = _
    simp only [h, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]
    rw [E.action.act_mul]
  exact ⟨SchemeTorsor.isoPullback (Q := .trivial G U) h
    (SchemeTorsor.isPullback_of_equivariant (Q := .trivial G U) h hw ha) ha⟩

section Link

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom]

omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve C.hom] in
/-- The line of a character of a bundle of the multiplicative group is a power of its line. -/
theorem nonempty_power [IsLocallyNoetherian C.left]
    {M : SchemeTorsor (multiplicativeGroupScheme k) C} {L : C.left.Modules} (i : bundleLine M ≅ L)
    (n : ULift.{u} ℤ) :
    Nonempty (M.associatedBundle (FDComod.character k n) ≅ integralPower L n.down) := by
  obtain ⟨U, hU, e, τ, he, hτ⟩ := SplitTorus.exists_character_frames M
  obtain ⟨f, hf, hf'⟩ := exists_integralPower_frames (e := fun y => i.hom.app (U y) (e ⟨1⟩ y))
    (fun y V hV => by
      convert (ConcreteCategory.bijective_of_isIso (i.hom.app V)).comp (he ⟨1⟩ y V hV) using 1
      funext a
      exact (congrArg (a • ·) (app_sectionRes i.hom hV _).symm).trans (i.hom.app_smul a _).symm)
    (u := fun y z => (τ y z).toHomUnits (Multiplicative.ofAdd ⟨1⟩)) (fun y z => by
      rw [← app_sectionRes, ← app_sectionRes, hτ, Scheme.Modules.Hom.app_smul]
      rfl) n.down
  obtain ⟨φ, -⟩ := Scheme.Modules.exists_iso_of_trivializingSections (fun x => ⟨x, hU x⟩) (he n) hf
    fun y z => ⟨_, hτ n y z, (hf' y z).trans (congrArg (· • _) (by
      rw [← map_zpow, ← ofAdd_zsmul]
      exact congrArg (fun m => τ y z (Multiplicative.ofAdd m)) (ULift.ext _ _ (mul_one n.down))))⟩
  exact ⟨φ⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {F : SchemeTorsor P.torusGroup C}

/-- A torus bundle can be identified with `ρ(ω)`, for a square root of `ω`, exactly if it is the
push-out of this root along the sum of the positive coroots. -/
theorem nonempty_iff {θ : CanonicalSquareRoot C.hom} :
    Nonempty (RhoIdentification P θ F) ↔ IsRhoTorsor P θ.lineBundle.obj F := by
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  refine ⟨fun ⟨i⟩ χ => ?_, fun hF => hF.nonempty_rhoIdentification⟩
  obtain ⟨b, -⟩ := i.exists_iso_pull (α := χ) (n := ⟨(∑ᶠ l ∈ P.positiveCoroots, l) χ⟩) rfl
  obtain ⟨c⟩ := nonempty_power (squareRootBundleLine θ) ⟨(∑ᶠ l ∈ P.positiveCoroots, l) χ⟩
  exact ⟨b ≪≫ c ≪≫ eqToIso (congrArg _ (finsum_positiveCoroots_apply P χ))⟩

/-- Over an open `U` of the curve, or of its product with a test scheme, a torus bundle can be
identified with `ρ(ω)|_U` exactly if it is isomorphic to the restriction of the bundle
`E = ρ(ω)`. -/
theorem nonempty_iff_restriction {θ : CanonicalSquareRoot C.hom} {E : SchemeTorsor P.torusGroup C}
    (hE : IsRhoTorsor P θ.lineBundle.obj E) {U : Over (Spec (CommRingCat.of k))}
    [IsLocallyNoetherian U.left] {F : SchemeTorsor P.torusGroup U} (j : U ⟶ C) :
    Nonempty (RhoIdentification P θ F j) ↔ Nonempty (F ≅ E.pullback j) :=
  hE.nonempty_rhoIdentification_iff

/-- Near every point of the curve the trivial torus bundle can be identified with `ρ(ω)`, though in
general not over the whole curve. -/
theorem exists_open_trivial {θ : CanonicalSquareRoot C.hom} {E : SchemeTorsor P.torusGroup C}
    (hE : IsRhoTorsor P θ.lineBundle.obj E) (x : C.left) :
    ∃ U : C.left.Opens, x ∈ U ∧ Nonempty (RhoIdentification P θ
      (SchemeTorsor.trivial P.torusGroup (openOver U)) (openι U)) := by
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  obtain ⟨U, hx, σ, hσ⟩ := SplitTorus.exists_local_sections E x
  have : IsLocallyNoetherian (openOver U).left := isLocallyNoetherian_of_isOpenImmersion U.ι
  exact ⟨U, hx, (nonempty_iff_restriction hE _).2 (nonempty_trivial_iso E hσ)⟩

omit [Algebra.FiniteType k H] in
/-- An identification over `U` restricts to every scheme over `U`. -/
theorem nonempty_restriction {θ : CanonicalSquareRoot C.hom} {U V : Over (Spec (CommRingCat.of k))}
    {F : SchemeTorsor P.torusGroup U} {j : U ⟶ C} (i : RhoIdentification P θ F j) (f : V ⟶ U) :
    Nonempty (RhoIdentification P θ (F.pullback f) (f ≫ j)) :=
  i.nonempty_pullback f

end Link

section Unique

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {θ : CanonicalSquareRoot C.hom} {M : SchemeTorsor (multiplicativeGroupScheme k) C}
  (l : bundleLine M ≅ θ.lineBundle.obj)

/-- The isomorphism `r` of a bundle with the line `θ` to the bundle of the square root keeps the
root: the function of each section of the root is pulled back to the function of the same
section. -/
def KeepsRoot (r : M ≅ squareRootBundle θ) : Prop :=
  ∀ (V : C.left.Opens) (s : Γ(θ.lineBundle.obj, V)),
    overMap r.hom.hom.left
      (by rw [Over.w (squareRootBundle θ).proj, Over.w r.hom.hom]; exact (Over.w M.proj).symm)
      (by rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, r.hom.hom_proj])
      (lineFunction ((squareRootBundleLine θ).inv.app V s)) = lineFunction (l.inv.app V s)

/-- The bundle of the square root is unique up to exactly one isomorphism that keeps the root, and
with it comes exactly one isomorphism of the torus bundles induced along `2ρ`. So `ρ(ω)` does not
depend on the choice of the bundle of the square root. -/
theorem existsUnique_iso {E : SchemeTorsor P.torusGroup C} {q : M.tot ⟶ E.tot}
    (hq : SchemeTorsor.IsInducing (twoRho P) q) :
    ∃! e : (M ≅ squareRootBundle θ) × (E ≅ rhoBundle P θ), KeepsRoot l e.1 ∧
      q ≫ e.2.hom.hom = e.1.hom.hom ≫ toInducedAlong (twoRho P) (squareRootBundle θ) := by
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  obtain ⟨r, hr, hu⟩ := BundleLine.existsUnique_iso (squareRootBundleLine θ ≪≫ l.symm)
  have h : SchemeTorsor.IsInducing (twoRho P) (toInducedAlong (twoRho P) (squareRootBundle θ)) :=
    ⟨toInducedAlong_proj _ _, act_toInducedAlong _ _⟩
  refine ⟨(r, hq.iso h r), ⟨fun V s => ?_, hq.comp_iso_hom h r⟩, fun e he => ?_⟩
  · exact (hr V ((squareRootBundleLine θ).inv.app V s)).trans
      (congrArg (fun t => lineFunction (l.inv.app V t))
        (congrArg (fun f : (_ : C.left.Modules) ⟶ _ => f.app V s)
          (squareRootBundleLine θ).inv_hom_id))
  · obtain rfl : e.1 = r := hu e.1 fun V s => Eq.trans (congrArg (fun t => BundleLine.pull e.1 V
      (lineFunction t)) (congrArg (fun f : (_ : C.left.Modules) ⟶ _ => f.app V s)
        (squareRootBundleLine θ).hom_inv_id)).symm (he.1 V ((squareRootBundleLine θ).hom.app V s))
    exact Prod.ext rfl (Iso.ext
      ((hq.existsUnique_hom h e.1.hom).unique he.2 (hq.comp_iso_hom h e.1)))

/-- An identification of a torus bundle amounts to a map to it from the bundle of the square root
that is equivariant along `2ρ`: each such map belongs to exactly one identification. -/
theorem existsUnique_map_eq {F : SchemeTorsor P.torusGroup C} {q : (squareRootBundle θ).tot ⟶ F.tot}
    (hq : SchemeTorsor.IsInducing (twoRho P) q) : ∃! i : RhoIdentification P θ F, i.map = q := by
  let i₀ : RhoIdentification P θ ((rhoBundle P θ).pullback (𝟙 C)) := ⟨Iso.refl _⟩
  have h₀ : SchemeTorsor.IsInducing (twoRho P) i₀.map := ⟨i₀.map_proj, i₀.act_map⟩
  have hi (i : RhoIdentification P θ F) : i.map = i₀.map ≫ i.iso.inv.hom := by
    rw [RhoIdentification.map, RhoIdentification.map, Category.assoc]
    exact congrArg (_ ≫ ·) (Category.id_comp _).symm
  refine ⟨⟨(h₀.iso hq (Iso.refl _)).symm⟩, (hi _).trans ((h₀.comp_iso_hom hq _).trans
    (Category.id_comp _)), fun i h => congrArg RhoIdentification.mk (Iso.symm_eq_iff.1 ?_)⟩
  exact Iso.ext ((h₀.existsUnique_hom hq (𝟙 _)).unique
    ((hi i).symm.trans (h.trans (Category.id_comp _).symm)) (h₀.comp_iso_hom hq _))

/-- Every bundle `M` with the line `θ` may stand for the bundle of the square root: a map from `M` to
`F` that is equivariant along `2ρ` belongs to exactly one identification of `F`, by exactly one
isomorphism of `M` with the chosen bundle that keeps the root. -/
theorem existsUnique_comp_map_eq {F : SchemeTorsor P.torusGroup C} {q : M.tot ⟶ F.tot}
    (hq : SchemeTorsor.IsInducing (twoRho P) q) :
    ∃! e : (M ≅ squareRootBundle θ) × RhoIdentification P θ F,
      KeepsRoot l e.1 ∧ e.1.hom.hom ≫ e.2.map = q := by
  have h : SchemeTorsor.IsInducing (twoRho P) (toInducedAlong (twoRho P) (squareRootBundle θ)) :=
    ⟨toInducedAlong_proj _ _, act_toInducedAlong _ _⟩
  obtain ⟨r, hr, hu⟩ := existsUnique_iso l hq
  have hq' : SchemeTorsor.IsInducing (twoRho P) (r.1.inv.hom ≫ q) :=
    ⟨by rw [Category.assoc, hq.proj, r.1.inv.hom_proj], by
      rw [reassoc_of% r.1.inv.act_hom, hq.act, comp_lift_assoc]
      simp⟩
  obtain ⟨i, hi, hi'⟩ := existsUnique_map_eq hq'
  have hc : r.1.hom.hom ≫ r.1.inv.hom = 𝟙 _ := congrArg SchemeTorsor.Hom.hom r.1.hom_inv_id
  have hc' : r.1.inv.hom ≫ r.1.hom.hom = 𝟙 _ := congrArg SchemeTorsor.Hom.hom r.1.inv_hom_id
  refine ⟨(r.1, i), ⟨hr.1, by rw [hi, reassoc_of% hc]⟩, fun e he => ?_⟩
  have hr' : e.1 = r.1 :=
    congrArg Prod.fst (hu (e.1, hq.iso h e.1) ⟨he.1, hq.comp_iso_hom h e.1⟩)
  exact Prod.ext hr' (hi' _ (by rw [← he.2, hr', reassoc_of% hc']))

end Unique

section RootIso

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : Pinning k H X}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {θ η : CanonicalSquareRoot C.hom}

/-- The form that is the tensor product of two sections of the square root. -/
def productForm {U : C.left.Opens} (u v : Γ(bundleLine (squareRootBundle θ), U)) :
    Γ(Scheme.canonicalBundle C.hom, U) :=
  θ.iso.hom.app U
    (Scheme.Modules.tmul ((squareRootBundleLine θ).hom.app U u)
      ((squareRootBundleLine θ).hom.app U v))

/-- The isomorphism `κ'` is `c` times `κ`. -/
def IsMultiple {L M : C.left.Modules} (c : k) (κ κ' : L ≅ M) : Prop :=
  ∀ (U : C.left.Opens) (s : Γ(L, U)), κ'.hom.app U s =
    (show Γ(C.left, U) from algebraMap k (overSections C.hom U) c) • κ.hom.app U s

include hG

/-- An identification gives exactly one isomorphism of the line of a simple root with `ω`. -/
theorem existsUnique_rootIso (i : RhoIdentification P.toBorelTorus θ F) {α : X}
    (hα : α ∈ P.simpleRoots) :
    ∃! κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom,
      i.IsRootIso κ :=
  i.existsUnique_isRootIso hG hα

variable (i : RhoIdentification P.toBorelTorus θ F)

/-- The isomorphism of a simple root takes the product of two sections of the square root to their
tensor product. -/
theorem rootIso_apply {α : X} (hα : α ∈ P.simpleRoots)
    {κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom}
    (hκ : i.IsRootIso κ) {U : C.left.Opens} {u v : Γ(bundleLine (squareRootBundle θ), U)}
    {s : Γ(F.associatedBundle (FDComod.character k α), U)}
    (h : i.pull U (lineFunction s) = lineFunction u * lineFunction v) :
    κ.hom.app U s = productForm u v := by
  obtain ⟨b, hb⟩ := i.exists_iso_pull (α := α) (n := ⟨2⟩)
    ((finsum_positiveCoroots_apply _ α).trans (finsum_positiveCoroots_eq_two P hG hα))
  have e : b.hom.app U s = b.hom.app U (κ.inv.app U (productForm u v)) :=
    lineFunction_injective (((hb U s).trans h).trans ((hb U _).trans (hκ U u v)).symm)
  have hb' (t) : b.inv.app U (b.hom.app U t) = t :=
    congrArg (fun f : F.associatedBundle _ ⟶ _ => f.app U t) b.hom_inv_id
  rw [← hb' s, e, hb']
  exact congrArg (fun f : Scheme.canonicalBundle C.hom ⟶ _ => f.app U _) κ.inv_hom_id

/-- The choice of the square root and of the identification is harmless: the isomorphisms of two
identifications, also with different square roots, differ by the values of the simple roots at one
point of the torus. -/
theorem exists_torusPoint (j : RhoIdentification P.toBorelTorus η F) :
    ∃ t : AddMonoidAlgebra k X →ₐ[k] k, ∀ α ∈ P.simpleRoots,
      ∀ κ κ' : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom,
        i.IsRootIso κ → j.IsRootIso κ' → IsMultiple (t (AddMonoidAlgebra.single α 1)) κ κ' :=
  i.exists_torusPoint hG j

end RootIso

section ProjectiveLine

open GLTwoBorelTorus

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

/-- On the projective line `GL₂` has a torus bundle that can be identified with `ρ(ω)`. -/
theorem exists_projectiveLine : ∃ F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k),
    Nonempty (Σ θ, RhoIdentification (glTwo k) θ F) :=
  exists_rhoIdentification_projectiveLine _

/-- On the projective line a torus bundle of `GL₂` whose root has the trivial line cannot be
identified with `ρ(ω)`. -/
theorem isEmpty_of_iso {F : SchemeTorsor (rootPinning k).toBorelTorus.torusGroup (projectiveLine k)}
    (e : F.associatedBundle (FDComod.character k ((1, -1) : ℤ × ℤ)) ≅
      structureModule (projectiveLine k).left) (θ : CanonicalSquareRoot (projectiveLine k).hom) :
    IsEmpty (RhoIdentification (rootPinning k).toBorelTorus θ F) := ⟨fun i => by
  have := LanglandsSatake.connectedSpace_glTwo k
  obtain ⟨κ, -⟩ := i.existsUnique_isRootIso (LanglandsSatake.isReductive_glTwo k)
    (simple_iff.2 rfl : ((1, -1) : ℤ × ℤ) ∈ (rootPinning k).simpleRoots)
  exact (isEmpty_canonicalBundle_line_iso k).false (κ.symm ≪≫ e)⟩

end ProjectiveLine

end LanglandsStatement.RhoIdentificationSanity

end
