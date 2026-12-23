import Canon.ClassicalLanglands.BunDeformation
import Canon.Lemmas.ClassicalLanglands.BunBorel.InducedExists
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Stack.Fibred

/-!
# The fibre of `Bun_B → Bun_T` at a torus bundle

For a reductive group in characteristic zero a `B`-bundle with a map to a fixed `T`-torsor `F` is
the same as a `B`-bundle with an isomorphism of its induced `T`-bundle with the inverse image of
`F`.

## Main definitions and results

* `HopfAlgebra.BorelTorus.torusFibre F`: the fibre of `Bun_B → Bun_T` at `F`;
* `HopfAlgebra.BorelTorus.isEquivalence_torusFibreToFixed`: it is `BunFixedTorus`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands AlgebraicGeometry.SchemeTorsor

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C Y Y' Y'' : Over (Spec (CommRingCat.of k))}

/-- Induced torsors map on along maps of torsors. -/
theorem InducesTorusTorsor.postcomp {q : Y' ⟶ Y} {f : Y ⟶ Y''} {E : SchemeTorsor P.borelGroup Y'}
    {F : SchemeTorsor P.torusGroup Y} {F' : SchemeTorsor P.torusGroup Y''} {h : E.tot ⟶ F.tot}
    (hi : InducesTorusTorsor q E F h) (e : MapOver f F F') :
    InducesTorusTorsor (q ≫ f) E F' (h ≫ e.hom) where
  comp_proj := by rw [Category.assoc, e.isPullback.w, reassoc_of% hi.comp_proj]
  torus_equivariant := by
    rw [reassoc_of% hi.torus_equivariant, e.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd,
      Category.assoc]
  radical_invariant := by rw [reassoc_of% hi.radical_invariant]

variable (F : SchemeTorsor P.torusGroup C)

/-- The fibre of `Bun_B → Bun_T` at the `k`-point `F`: a `B`-bundle over a base `S` with a map of
the induced `T`-bundle to `F` over `S → Spec k`, that is, an isomorphism with the inverse image of
`F`. -/
abbrev torusFibre : Type (u + 1) :=
  CostructuredArrow (BunInduced.toBunTorus : P.BunInduced C ⥤ _) (Bun.ofTorsor F)

variable {F}

/-- The map of the induced `T`-bundle to `F`. -/
def torusFibre.toTorsor (x : torusFibre F) :
    MapOver (fst C x.left.bundle.base) x.left.torusTorsor F :=
  x.hom.map.compOver (.ofPullback F _) (whiskerLeft_fst _ _)

theorem torusFibre.comp_toTorsor {x y : torusFibre F} (f : x ⟶ y) :
    f.left.torus.map.hom ≫ (toTorsor y).hom = (toTorsor x).hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.pullbackFst _)
    (congrArg (fun m => m.map.hom) (CostructuredArrow.w f)))

/-- The `B`-bundle of a point of the fibre, with its map to `F`. -/
def torusFibreToFixed : torusFibre F ⥤ P.BunFixedTorus C F where
  obj x :=
    { bundle := x.left.bundle
      toFixed := x.left.toTorus ≫ (torusFibre.toTorsor x).hom
      induces := by
        have := x.left.inducesTorus.postcomp (torusFibre.toTorsor x)
        rwa [Category.id_comp] at this }
  map {x y} f :=
    { bundle := f.left.bundle
      hom_toFixed := by
        rw [reassoc_of% f.left.hom_toTorus, torusFibre.comp_toTorsor] }
  map_id _ := rfl
  map_comp _ _ := rfl

variable (F) [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **`Bun_{N,F}` is the fibre of `Bun_B → Bun_T`** at `F`, for a reductive group. -/
theorem isEquivalence_torusFibreToFixed (hG : IsReductive k H) :
    (torusFibreToFixed (F := F)).IsEquivalence := by
  classical
  obtain ⟨deg, hdeg, -⟩ := P.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨r, hr⟩ := P.exists_torusRetraction hinj hdeg
  have hiff {Y Y' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
      {E : SchemeTorsor P.borelGroup Y'} {G : SchemeTorsor P.torusGroup Y} {h : E.tot ⟶ G.tot} :=
    inducesTorusTorsor_iff (q := q) (E := E) (F := G) (h := h) hinj hr
  -- maps out of the induced torsor are those out of the `B`-torsor
  have hu (a : P.BunInduced C) {h : a.bundle.torsor.tot ⟶ F.tot}
      (hh : InducesTorusTorsor (fst C a.bundle.base) a.bundle.torsor F h) :
      ∃! θ : a.torusTorsor.tot ⟶ F.tot, a.toTorus ≫ θ = h ∧
        θ ≫ F.proj = a.torusTorsor.proj ≫ fst C a.bundle.base ∧
          a.torusTorsor.act ≫ θ = lift (fst _ _ ≫ θ) (snd _ _) ≫ F.act :=
    existsUnique_induced_desc _ a.toTorus
      (a.inducesTorus.comp_proj.trans (Category.comp_id _)) (hiff.1 a.inducesTorus).2 h
        hh.comp_proj (hiff.1 hh).2
  exact
    { faithful := ⟨fun {x y} f g h => by
        obtain ⟨l, -, hl⟩ := existsUnique_bunInduced_lift hinj hr f.left.bundle
        exact CostructuredArrow.hom_ext _ _ ((hl f.left rfl).trans
          (hl g.left (congrArg BunFixedTorus.Hom.bundle h).symm).symm)⟩
      full := ⟨fun {x y} φ => by
        obtain ⟨l, hl, -⟩ := existsUnique_bunInduced_lift (a := x.left) (b := y.left) hinj hr
          φ.bundle
        have h1 : l.torus.map.hom ≫ (torusFibre.toTorsor y).hom = (torusFibre.toTorsor x).hom := by
          let e := l.torus.map.compOver (torusFibre.toTorsor y) (whiskerLeft_fst _ _)
          refine (hu x.left (torusFibreToFixed.obj x).induces).unique
            ⟨?_, e.isPullback.w, e.act_hom⟩
            ⟨rfl, (torusFibre.toTorsor x).isPullback.w, (torusFibre.toTorsor x).act_hom⟩
          rw [← reassoc_of% l.hom_toTorus, hl]
          exact φ.hom_toFixed
        have hw : BunInduced.toBunTorus.map l ≫ y.hom = x.hom := by
          refine Bun.Hom.ext' (Over.mkIdTerminal.hom_ext _ _)
            ((F.isPullback_pullbackFst _).hom_ext ((Category.assoc _ _ _).trans h1) ?_)
          exact (BunInduced.toBunTorus.map l ≫ y.hom).map.isPullback.w.trans
            ((congrArg (x.left.torusTorsor.proj ≫ C ◁ ·) (Over.mkIdTerminal.hom_ext _ _)).trans
              x.hom.map.isPullback.w.symm)
        exact ⟨CostructuredArrow.homMk l hw, BunFixedTorus.Hom.ext hl⟩⟩
      essSurj := ⟨fun y => by
        obtain ⟨b, t, i⟩ := y
        obtain ⟨a, rfl⟩ := exists_bunInduced_bundle_eq hinj hr b
        obtain ⟨θ, ⟨h1, h2, h3⟩, -⟩ := hu a i
        let e : MapOver (fst C a.bundle.base) a.torusTorsor F :=
          ⟨θ, isPullback_of_equivariant θ h2 h3, h3⟩
        let c : a.bundle.base ⟶ pointBase k := Over.mkIdTerminal.from _
        let m : a.torusBundle ⟶ Bun.ofTorsor F :=
          ⟨c, (MapOver.ofPullback F _).lift e (C ◁ c) (whiskerLeft_fst _ _)⟩
        have hm : (torusFibre.toTorsor (CostructuredArrow.mk (Y := a) m)).hom = θ :=
          IsPullback.lift_fst _ _ _ _
        have ht : t = (torusFibreToFixed.obj (CostructuredArrow.mk (Y := a) m)).toFixed :=
          h1.symm.trans (congrArg (a.toTorus ≫ ·) hm.symm)
        subst ht
        exact ⟨CostructuredArrow.mk (Y := a) m, ⟨Iso.refl _⟩⟩⟩ }

end HopfAlgebra.BorelTorus

end
