import Canon.Lemmas.CobordismProgram.SphereGamma.Interleaving
import Canon.Lemmas.DerivedGeometry.ClosedSupport.KoszulCells
import Canon.Lemmas.DerivedGeometry.ReducedPoints.QuotientByPowers
import Canon.Lemmas.LanglandsSpectral.SL.KoszulTowerMaps

/-!
# Maps out of the Koszul algebras of the powers of a list of cycles

For a list of cycles of degree zero of a semifree algebra `R` the Koszul algebras of their `n`th
powers form a tower of semifree algebras under `R`. The cycles are nilpotent in homology under every
map out of a stage; restriction of mapping objects from a stage to `R` is a Kan fibration; and a
sphere in its fibre over a map that makes the cycles nilpotent fills at a later stage.

## Main definitions and results

* `DerivedGeometry.koszulPowers`, `DerivedGeometry.toKoszulPowers`: the tower and the maps from `R`.
* `DerivedGeometry.fibration_sPrecomp_toKoszulPowers`: the fibration.
* `DerivedGeometry.exists_fill_koszulPowers`: the fillers.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory HomotopicalAlgebra CommDGAlgCat
open SSet.modelCategoryQuillen

noncomputable section

namespace SSet

/-- If the colimit of a sequence over `Y` maps to `Y` by a trivial fibration, every sphere in a
stage with a filler in `Y` fills at a later stage over it. -/
theorem exists_fill_of_rlp_desc {F : ℕ ⥤ SSet.{u}} (r : Cocone F) {c : Cocone F}
    (hc : IsColimit c) (h : I.rlp (hc.desc r)) {n d : ℕ} (a : (∂Δ[d] : SSet.{u}) ⟶ F.obj n)
    (b : Δ[d] ⟶ r.pt) (hab : a ≫ r.ι.app n = ∂Δ[d].ι ≫ b) :
    ∃ (m : ℕ) (h : n ≤ m) (w : Δ[d] ⟶ F.obj m),
      ∂Δ[d].ι ≫ w = a ≫ F.map (homOfLE h) ∧ w ≫ r.ι.app m = b := by
  have := h _ (boundary_ι_mem_I d)
  have sq : CommSq (a ≫ c.ι.app n) ∂Δ[d].ι (hc.desc r) b := ⟨by rw [Category.assoc, hc.fac, hab]⟩
  obtain ⟨p, w, hw⟩ := CobordismProgram.SphereGamma.exists_stage hc sq.lift
  obtain ⟨m, hm, e⟩ := CobordismProgram.SphereGamma.exists_stage_eq hc
    (∂Δ[d].ι ≫ w ≫ F.map (homOfLE (le_max_right n p))) (a ≫ F.map (homOfLE (le_max_left n p))) (by
      simp only [Category.assoc, c.w]
      rw [hw, sq.fac_left])
  refine ⟨m, (le_max_left n p).trans hm,
    w ≫ F.map (homOfLE (le_max_right n p)) ≫ F.map (homOfLE hm), ?_, ?_⟩
  · simpa only [Category.assoc, ← Functor.map_comp, homOfLE_comp] using e
  · rw [← hc.fac, Category.assoc, Category.assoc, c.w_assoc, c.w_assoc, ← Category.assoc, hw,
      sq.fac_right]

/-- Constant maps at a vertex of a subcomplex lie in it. -/
theorem const_mem {X Y : SSet.{u}} {C : Y.Subcomplex} {y : Y _⦋0⦌} (hy : y ∈ C.obj (op ⦋0⦌))
    {e : SimplexCategoryᵒᵖ} (x : X.obj e) : (SSet.const y : X ⟶ Y).app e x ∈ C.obj e :=
  C.map (SimplexCategory.const e.unop ⦋0⦌ 0).op hy

end SSet

namespace DerivedGeometry

open LanglandsSpectral (nilpotentMaps sPrecomp_homOfMap_eq_mapsPrecomp)
open CoherentNerve (sPrecomp)

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Maps out of an algebra with an odd generator restrict by Kan fibrations. -/
theorem fibration_mapsPrecomp_toAdjoinOdd {B : CommDGAlgCat.{u} k} (G : zeroCycles B)
    (S : CommDGAlgCat.{u} k) : Fibration (mapsPrecomp S (toAdjoinOdd G)) := by
  have hG : ∀ _ : PUnit.{u + 1}, G.1 ∈ B.obj.deg (((1 : ℕ) : ℤ) - 1) := fun _ => by
    simpa using G.2.1
  let E := CellExtension.ofCycles B (fun _ : PUnit.{u + 1} => 1) (fun _ => G.1) hG fun _ => G.2.2
  obtain ⟨φ, hφ, hφy⟩ := CommDGAlgCat.exists_desc_adjoinOdd G E.incl
    ⟨E.gen PUnit.unit, E.gen_mem PUnit.unit⟩
    (CellExtension.ofCycles_d_gen (B := B) (fun _ : PUnit.{u + 1} => 1) (fun _ => G.1) hG
      (fun _ => G.2.2) PUnit.unit)
  let ψ : E.total ⟶ CommDGAlgCat.adjoinOdd G :=
    CellExtension.liftCycles (fun _ : PUnit.{u + 1} => 1) (fun _ => G.1) hG (fun _ => G.2.2)
      (toAdjoinOdd G) (y := fun _ => oddGenerator G)
      (fun _ => by exact CommDGAlgCat.oddGenerator_mem G)
      (fun _ => CommDGAlgCat.d_oddGenerator G)
  have hψ : E.incl ≫ ψ = toAdjoinOdd G := CellExtension.incl_lift _ _ _
  have hψy : ψ.hom.toAlgHom (E.gen PUnit.unit) = oddGenerator G :=
    CellExtension.extend_gen (E := E) (toAdjoinOdd G) (y := fun _ => oddGenerator G)
      (fun _ => by exact CommDGAlgCat.oddGenerator_mem G) PUnit.unit
  have : IsIso ψ := ⟨φ, CellExtension.hom_ext (by rw [← Category.assoc, hψ, hφ, Category.comp_id])
      fun _ => (congrArg φ.hom.toAlgHom hψy).trans hφy,
    CommDGAlgCat.adjoinOdd_hom_ext G (by rw [← Category.assoc, hφ, hψ, Category.comp_id])
      ((congrArg ψ.hom.toAlgHom hφy).trans hψy)⟩
  have : IsIso (mapsPrecomp S ψ) :=
    ⟨mapsPrecomp S (inv ψ), by rw [← mapsPrecomp_comp, IsIso.inv_hom_id, mapsPrecomp_id],
      by rw [← mapsPrecomp_comp, IsIso.hom_inv_id, mapsPrecomp_id]⟩
  have : Fibration (mapsPrecomp S E.incl) := fibration_mapsPrecomp_ofCycles
    (fun _ : PUnit.{u + 1} => 1) (fun _ => G.1) hG (fun _ => G.2.2) S
  rw [← hψ, mapsPrecomp_comp]
  infer_instance

/-- Maps out of the Koszul algebras of powers restrict by Kan fibrations. -/
theorem fibration_mapsPrecomp_koszulStage {A : CommDGAlgCat.{u} k} (l : List (zeroCycles A))
    (n : ℕ) (S : CommDGAlgCat.{u} k) :
    Fibration (mapsPrecomp S ((koszulStage l).base.app (op n))) := by
  induction l with
  | nil =>
    show Fibration (mapsPrecomp S (𝟙 A))
    rw [mapsPrecomp_id]
    infer_instance
  | cons f l ih =>
    have := fibration_mapsPrecomp_toAdjoinOdd
      (zeroCyclesMap ((koszulStage l).base.app (op n)) f ^ n) S
    exact fibration_mapsPrecomp_comp ((koszulStage l).base.app (op n)) (toAdjoinOdd _)

/-- The maps out of `A` at which all cycles of a list are nilpotent in homology. -/
def nilpotentPart (A S : CommDGAlgCat.{u} k) (l : List (zeroCycles A)) :
    (mapsUnderForms A S : SSet.{u}).Subcomplex where
  obj d := {φ | ∀ f ∈ l, φ ∈ (nilpotentMaps A S f).obj d}
  map θ _ hφ f hf := (nilpotentMaps A S f).map θ (hφ f hf)

/-- Spheres of maps out of the Koszul algebras of powers over a map that makes the cycles nilpotent
fill at a later stage. -/
theorem exists_fill_mapsPrecomp_koszulStage {A S : CommDGAlgCat.{u} k} {l : List (zeroCycles A)}
    (g : (mapsUnderForms A S : SSet.{u}) _⦋0⦌)
    (hg : ∀ f ∈ l, IsNilpotent (ReducedPoints.mapsClass g (𝟙 _) f)) (n d : ℕ)
    (a : (∂Δ[d] : SSet.{u}) ⟶ (mapsUnderForms ((koszulStage l).tower.obj (op n)) S : SSet.{u}))
    (ha : a ≫ mapsPrecomp S ((koszulStage l).base.app (op n)) = SSet.const g) :
    ∃ (m : ℕ) (h : n ≤ m)
      (w : Δ[d] ⟶ (mapsUnderForms ((koszulStage l).tower.obj (op m)) S : SSet.{u})),
      ∂Δ[d].ι ≫ w = a ≫ mapsPrecomp S ((koszulStage l).tower.map (homOfLE h).op) ∧
        w ≫ mapsPrecomp S ((koszulStage l).base.app (op m)) = SSet.const g := by
  let C := nilpotentPart A S l
  have hC : g ∈ C.obj (op ⦋0⦌) := fun f hf θ =>
    (ReducedPoints.mapsClass_eq g (𝟙 _) θ) ▸ hg f hf
  have : Mono C.ι := inferInstanceAs (Mono (Subfunctor.ι _))
  let a' : (∂Δ[d] : SSet.{u}) ⟶ (towerMaps (koszulStage l).base C).obj n :=
    SSet.Subcomplex.lift a (by
      rintro e _ ⟨x, rfl⟩
      have h := SSet.const_mem hC x
      rw [← ha] at h
      exact h)
  let b : (Δ[d] : SSet.{u}) ⟶ (C : SSet.{u}) := SSet.const ⟨g, hC⟩
  have hb : b ≫ C.ι = SSet.const g := SSet.const_comp _ _
  have h₀ : (∂Δ[d].ι ≫ b) ≫ C.ι = SSet.const g := by rw [Category.assoc, hb, SSet.comp_const]
  let c := colimit.cocone (towerMaps (koszulStage l).base C)
  have hc : IsColimit c := colimit.isColimit _
  obtain ⟨m, h, w, hw, hwg⟩ := SSet.exists_fill_of_rlp_desc
    (towerMapsCocone (koszulStage l).base C) hc (rlp_boundary_towerMaps (fun t ht j => by
      refine exists_vertex_fill_koszulStage t (fun f hf => ?_) j
      have h := ht f hf (𝟙 _)
      unfold ReducedPoints.mapsClass at h
      rwa [Equiv.apply_symm_apply] at h) (fun {p j} s hs t ht hst => by
      let θ : op ⦋p + 1⦌ ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ ⦋p + 1⦌ 0).op
      refine exists_fill_koszulStage s hs t hst θ fun f hf => ?_
      have h := ht f hf θ
      unfold ReducedPoints.mapsClass at h
      rwa [Equiv.apply_symm_apply] at h) hc) a' b (by
      exact (cancel_mono C.ι).1 (ha.trans h₀.symm))
  exact ⟨m, h, w ≫ (C.preimage _).ι, congrArg (· ≫ (C.preimage _).ι) hw,
    (congrArg (· ≫ C.ι) hwg).trans hb⟩

/-- The cycles are nilpotent under every map out of a stage. -/
theorem isNilpotent_mapsClass_koszulStage {A S : CommDGAlgCat.{u} k}
    (hA : ∀ i : ℤ, i < 0 → ∀ a ∈ A.obj.deg i, a = 0) {l : List (zeroCycles A)} {f : zeroCycles A}
    (hf : f ∈ l) (n : ℕ) {d : SimplexCategoryᵒᵖ}
    (φ : (mapsUnderForms ((koszulStage l).tower.obj (op n)) S : SSet.{u}).obj d)
    (θ : d ⟶ op ⦋0⦌) :
    IsNilpotent (ReducedPoints.mapsClass
      ((mapsPrecomp S ((koszulStage l).base.app (op n))).app d φ) θ f) := by
  let b := (koszulStage l).base.app (op n)
  have h : IsNilpotent (toZeroHomology _ (zeroCyclesMap b f)) := by
    have h : toZeroHomology A f ^ n ∈ RingHom.ker (mapZeroHomology b) := by
      rw [ker_mapZeroHomology_koszulStage hA]
      exact Ideal.subset_span ⟨f, hf, rfl⟩
    exact ⟨n, (map_pow (mapZeroHomology b) _ n).symm.trans h⟩
  have h' := h.map (mapZeroHomology (mapsUnderFormsEquiv _ S d φ ≫ (tensorForms S).map θ))
  rw [ReducedPoints.mapsClass, mapsUnderFormsEquiv_mapsPrecomp, Category.assoc]
  exact h'

variable (R : (semifreeAlgebras k).Obj) (l : List (zeroCycles R.1))

/-- The Koszul algebra of the `n`th powers of a list of cycles, in semifree algebras. -/
def koszulPower (n : ℕᵒᵖ) : (semifreeAlgebras k).Obj :=
  ⟨(koszulStage l).tower.obj n, isSemifree_koszulStage l R.2 n⟩

/-- The tower of the Koszul algebras of powers, in semifree algebras. -/
def koszulPowers : ℕᵒᵖ ⥤ (semifreeAlgebras k).Obj where
  obj := koszulPower R l
  map {n m} g :=
    homOfMap (X := koszulPower R l n) (Y := koszulPower R l m) ((koszulStage l).tower.map g)
  map_id n :=
    (congrArg (fun g : (koszulPower R l n).1 ⟶ (koszulPower R l n).1 => homOfMap g)
      ((koszulStage l).tower.map_id n)).trans homOfMap_id
  map_comp {n m p} g h :=
    (congrArg (fun g : (koszulPower R l n).1 ⟶ (koszulPower R l p).1 => homOfMap g)
      ((koszulStage l).tower.map_comp g h)).trans
      (homOfMap_comp (X := koszulPower R l n) (Y := koszulPower R l m) (Z := koszulPower R l p) _ _)

/-- The maps of `R` to the stages. -/
def toKoszulPowers : (Functor.const ℕᵒᵖ).obj R ⟶ koszulPowers R l where
  app n := homOfMap (X := R) (Y := koszulPower R l n) ((koszulStage l).base.app n)
  naturality n m g := by
    refine (Category.id_comp _).trans (Eq.trans ?_
      (homOfMap_comp (X := R) (Y := koszulPower R l n) (Z := koszulPower R l m) _ _))
    exact congrArg (fun h : R.1 ⟶ (koszulPower R l m).1 => homOfMap h)
      ((Category.id_comp _).symm.trans ((koszulStage l).base.naturality g))

/-- Precomposition with the map to a stage is that of maps of algebras. -/
theorem sPrecomp_toKoszulPowers (n : ℕ) (Z : (semifreeAlgebras k).Obj) :
    sPrecomp ((toKoszulPowers R l).app (op n)) Z =
      mapsPrecomp Z.1 ((koszulStage l).base.app (op n)) :=
  sPrecomp_homOfMap_eq_mapsPrecomp (X := R) (Y := koszulPower R l (op n)) _ Z

/-- It is a Kan fibration. -/
theorem fibration_sPrecomp_toKoszulPowers (n : ℕ) (Z : (semifreeAlgebras k).Obj) :
    Fibration (sPrecomp ((toKoszulPowers R l).app (op n)) Z) := by
  rw [sPrecomp_toKoszulPowers]
  exact fibration_mapsPrecomp_koszulStage l n Z.1

variable {R l} {Z : (semifreeAlgebras k).Obj}

/-- **Spheres of maps out of the stages over a map that makes the cycles nilpotent fill** at a later
stage. -/
theorem exists_fill_koszulPowers (g : R ⟶ Z)
    (hg : ∀ f ∈ l, IsNilpotent (ReducedPoints.mapsClass (S := Z.1) (homEquiv' R Z g) (𝟙 _) f))
    (n d : ℕ) (a : (∂Δ[d] : SSet.{u}) ⟶ sHom ((koszulPowers R l).obj (op n)) Z)
    (ha : a ≫ sPrecomp ((toKoszulPowers R l).app (op n)) Z = SSet.const (homEquiv' R Z g)) :
    ∃ (m : ℕ) (h : n ≤ m) (w : Δ[d] ⟶ sHom ((koszulPowers R l).obj (op m)) Z),
      ∂Δ[d].ι ≫ w = a ≫ sPrecomp ((koszulPowers R l).map (homOfLE h).op) Z ∧
        w ≫ sPrecomp ((toKoszulPowers R l).app (op m)) Z = SSet.const (homEquiv' R Z g) := by
  obtain ⟨m, h, w, hw, hwg⟩ := exists_fill_mapsPrecomp_koszulStage (S := Z.1)
    (homEquiv' R Z g) hg n d a ((congrArg (a ≫ ·) (sPrecomp_toKoszulPowers R l n Z)).symm.trans ha)
  exact ⟨m, h, w, hw.trans (congrArg (a ≫ ·) (sPrecomp_homOfMap_eq_mapsPrecomp
    (X := koszulPower R l (op m)) (Y := koszulPower R l (op n)) _ Z).symm),
    (congrArg (w ≫ ·) (sPrecomp_toKoszulPowers R l m Z)).trans hwg⟩

variable (R l) in
/-- **The cycles are nilpotent over every stage.** -/
theorem isNilpotent_mapsClass_toKoszulPowers {f : zeroCycles R.1} (hf : f ∈ l) (n : ℕ)
    (g : (koszulPowers R l).obj (op n) ⟶ Z) :
    IsNilpotent (ReducedPoints.mapsClass (S := Z.1)
      (homEquiv' R Z ((toKoszulPowers R l).app (op n) ≫ g)) (𝟙 _) f) := by
  have hg : homEquiv' R Z ((toKoszulPowers R l).app (op n) ≫ g) =
      (mapsPrecomp Z.1 ((koszulStage l).base.app (op n))).app (op ⦋0⦌)
        (homEquiv' (koszulPower R l (op n)) Z g) := by
    rw [← sPrecomp_toKoszulPowers, CoherentNerve.homEquiv'_comp, ← CoherentNerve.constSimplex_zero]
    rfl
  rw [hg]
  exact isNilpotent_mapsClass_koszulStage (fun _ hi _ ha =>
    (FreeGenerators.nonempty_of_isSemifree R.2).some.eq_zero_of_neg hi ha) hf n _ _

end DerivedGeometry

end
