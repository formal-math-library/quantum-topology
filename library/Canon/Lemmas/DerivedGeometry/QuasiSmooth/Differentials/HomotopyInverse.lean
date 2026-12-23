import Canon.DerivedGeometry.DG.HomBaseChange
import Canon.DerivedGeometry.DG.Kernel
import Canon.DerivedGeometry.DG.Perfect
import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.Free

/-!
# Homotopy inverses of resolutions and their base change

A semifree resolution of a module isomorphic to a semifree module is a homotopy equivalence with
it, and base change along any map of algebras keeps homotopy inverses.

* `DerivedGeometry.SemifreeModule.exists_homD_eq_comp_sub_id`: the homotopy inverse;
* `DerivedGeometry.SemifreeModule.homBaseChange_mem_homCycles`: base change of cycles of maps;
* `DerivedGeometry.SemifreeModule.homBaseChange_comp_sub_id`: base change of the homotopy;
* `DerivedGeometry.FreeGenerators.exists_retraction_of_resolution`: the case of differentials.
-/

universe u v

open CategoryTheory DirectSum

namespace DerivedGeometry

open DGModule

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

namespace SemifreeModule

variable {F G : SemifreeModule A}

/-- The map underlying a map of dg modules is a cycle of degree zero. -/
theorem mem_homCycles_of_hom {M N : DGModule A} (f : M ⟶ N) :
    f.toLinearMap.toAddMonoidHom ∈ homCycles M N 0 := by
  refine ⟨⟨fun {m x} hx => ?_, fun {e a} _ x => ?_⟩, ?_⟩
  · rw [add_zero]
    exact f.map_mem hx
  · rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
    exact f.toLinearMap.map_smul a x
  · show homD M N 0 f.toLinearMap.toAddMonoidHom = 0
    ext x
    simp [f.map_d]

/-- A quasi-isomorphism into a semifree module has a right inverse up to homotopy. -/
theorem exists_homD_eq_comp_sub_id {M : DGModule A} (p : homCycles M F.toDGModule 0)
    (hsurj : ∀ n, ∀ y ∈ F.toDGModule.cycles n, ∃ x ∈ M.cycles n,
      p.1 x - y ∈ F.toDGModule.boundaries n)
    (hinj : ∀ n, ∀ x ∈ M.cycles n, p.1 x ∈ F.toDGModule.boundaries n → x ∈ M.boundaries n) :
    ∃ g ∈ homCycles F.toDGModule M 0, ∃ h ∈ gradedHom F.toDGModule F.toDGModule 1,
      homD F.toDGModule F.toDGModule 1 h =
        p.1.comp g - AddMonoidHom.id F.toDGModule.carrier := by
  obtain ⟨c, hc⟩ :=
    (homComp_bijective (F := F) (isQuasiIsoMap_of_homology p hsurj hinj) 0).2 (homId F.toDGModule)
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective c
  have h := AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq_iff_sub_mem.1 hc)
  obtain ⟨h, hh, hd⟩ := h
  refine ⟨g.1, g.2, h, ?_, ?_⟩
  · rwa [zero_add] at hh
  · rw [zero_add] at hd
    exact hd

variable (φ : A ⟶ B)

theorem homBaseChange_mem_homCycles {n : ℤ} {f : F.toDGModule.carrier →+ G.toDGModule.carrier}
    (hf : f ∈ homCycles F.toDGModule G.toDGModule n) :
    homBaseChange (F := F) (G := G) φ n f ∈
      homCycles (F.baseChange φ).toDGModule (G.baseChange φ).toDGModule n := by
  refine ⟨homBaseChange_mem hf.1, ?_⟩
  show homD _ _ n _ = 0
  rw [homD_homBaseChange hf.1, show homD F.toDGModule G.toDGModule n f = 0 from hf.2]
  show (homBaseChange φ (n - 1) 0 : (F.basis →₀ B.carrier) →+ (G.basis →₀ B.carrier)) = 0
  refine Finsupp.addHom_ext fun i c => ?_
  rw [homBaseChange_single]
  simp

theorem toBaseChange_single_one (i : G.basis) :
    G.toBaseChange φ (Finsupp.single i 1) = Finsupp.single i 1 := by
  rw [show G.toBaseChange φ (Finsupp.single i 1) = Finsupp.single i (φ.toAlgHom 1) from
    Finsupp.mapRange_single (hf := map_zero φ.toAlgHom) .., map_one]

/-- Base change of maps of degree zero respects composition and the identity. -/
theorem homBaseChange_comp_sub {f : (F.basis →₀ A.carrier) →+ (G.basis →₀ A.carrier)}
    (hf : f ∈ homCycles F.toDGModule G.toDGModule 0)
    (g : (G.basis →₀ A.carrier) →+ (F.basis →₀ A.carrier)) (x : G.basis →₀ B.carrier) :
    homBaseChange φ 0 f (homBaseChange φ 0 g x) - x =
      homBaseChange φ (1 - 1) (f.comp g - AddMonoidHom.id _) x := by
  have htw : ∀ b : B.carrier, Twist.twistPow B 0 b = b := fun b => by
    induction b using DirectSum.Decomposition.inductionOn B.deg with
    | zero => simp
    | add b b' hb hb' => simp [hb, hb']
    | @homogeneous m b => rw [Twist.twistPow_apply 0 b.2]; simp
  have hsm : ∀ (b : B.carrier) (y : F.basis →₀ B.carrier),
      homBaseChange φ 0 f (b • y) = b • homBaseChange φ 0 f y := fun b y =>
    map_smul_eq (⟨_, homBaseChange_mem_homCycles φ hf⟩ :
      homCycles (F.baseChange φ).toDGModule (G.baseChange φ).toDGModule 0) b y
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, ← hx, ← hy]; abel
  | single i c =>
    rw [homBaseChange_single, homBaseChange_single, hsm, sub_self, htw,
      homBaseChange_toBaseChange hf.1, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply, map_sub, smul_sub, toBaseChange_single_one, Finsupp.smul_single,
      smul_eq_mul, mul_one]

/-- Base change turns a homotopy from the identity to a composite into one between the base
changes. -/
theorem homBaseChange_comp_sub_id {f : F.toDGModule.carrier →+ G.toDGModule.carrier}
    {g : G.toDGModule.carrier →+ F.toDGModule.carrier}
    (hf : f ∈ homCycles F.toDGModule G.toDGModule 0)
    {h : G.toDGModule.carrier →+ G.toDGModule.carrier}
    (hh : h ∈ gradedHom G.toDGModule G.toDGModule 1)
    (hd : homD G.toDGModule G.toDGModule 1 h =
      f.comp g - AddMonoidHom.id G.toDGModule.carrier) (x : G.basis →₀ B.carrier) :
    homBaseChange (F := F) (G := G) φ 0 f (homBaseChange (F := G) (G := F) φ 0 g x) - x =
      homD (G.baseChange φ).toDGModule (G.baseChange φ).toDGModule 1
        (homBaseChange (F := G) (G := G) φ 1 h) x :=
  (homBaseChange_comp_sub φ (f := f) hf g x).trans (DFunLike.congr_fun
    ((homD_homBaseChange (φ := φ) hh).trans
      (congrArg (homBaseChange (F := G) (G := G) φ (1 - 1)) hd)) x).symm

/-- Base change keeps vanishing homology along a retraction up to homotopy. -/
theorem homologyVanishes_baseChange_of_retraction {f : F.toDGModule.carrier →+ G.toDGModule.carrier}
    (hf : f ∈ homCycles F.toDGModule G.toDGModule 0)
    {g : G.toDGModule.carrier →+ F.toDGModule.carrier}
    (hg : g ∈ homCycles G.toDGModule F.toDGModule 0)
    {h : G.toDGModule.carrier →+ G.toDGModule.carrier}
    (hh : h ∈ gradedHom G.toDGModule G.toDGModule 1)
    (hd : homD G.toDGModule G.toDGModule 1 h =
      f.comp g - AddMonoidHom.id G.toDGModule.carrier) {n : ℤ}
    (hF : (F.baseChange φ).toDGModule.HomologyVanishes n) :
    (G.baseChange φ).toDGModule.HomologyVanishes n := by
  intro z hz
  let P : homCycles (F.baseChange φ).toDGModule (G.baseChange φ).toDGModule 0 :=
    ⟨_, homBaseChange_mem_homCycles φ hf⟩
  let J : homCycles (G.baseChange φ).toDGModule (F.baseChange φ).toDGModule 0 :=
    ⟨_, homBaseChange_mem_homCycles φ hg⟩
  let H : (G.baseChange φ).toDGModule.carrier →+ (G.baseChange φ).toDGModule.carrier :=
    homBaseChange (F := G) (G := G) φ 1 h
  have hH := homBaseChange_mem (φ := φ) hh
  obtain ⟨w, hw, hdw⟩ := hF (x := J.1 z)
    ⟨homCycles_zero_mem J hz.1, (homCycles_zero_d J z).symm.trans
      ((congrArg J.1 hz.2).trans (map_zero J.1))⟩
  refine ⟨P.1 w - H z, sub_mem (homCycles_zero_mem P hw) (hH.1 hz.1), ?_⟩
  have key : P.1 (J.1 z) - z = (G.baseChange φ).toDGModule.d (H z) -
      ((1 : ℤ).negOnePow : ℤ) • H ((G.baseChange φ).toDGModule.d z) :=
    homBaseChange_comp_sub_id φ hf hh hd z
  rw [show (G.baseChange φ).toDGModule.d z = 0 from hz.2, map_zero, smul_zero, sub_zero] at key
  rw [map_sub, ← homCycles_zero_d P, hdw, ← key, sub_sub_cancel]

/-- A map of semifree modules that is bijective on homology has a homotopy inverse: right inverses
up to homotopy on both sides. -/
theorem exists_homotopyInverse (p : homCycles F.toDGModule G.toDGModule 0)
    (hsurj : ∀ n, ∀ y ∈ G.toDGModule.cycles n, ∃ x ∈ F.toDGModule.cycles n,
      p.1 x - y ∈ G.toDGModule.boundaries n)
    (hinj : ∀ n, ∀ x ∈ F.toDGModule.cycles n,
      p.1 x ∈ G.toDGModule.boundaries n → x ∈ F.toDGModule.boundaries n) :
    ∃ g ∈ homCycles G.toDGModule F.toDGModule 0,
      (∃ h ∈ gradedHom G.toDGModule G.toDGModule 1, homD G.toDGModule G.toDGModule 1 h =
        p.1.comp g - AddMonoidHom.id G.toDGModule.carrier) ∧
      ∃ p' ∈ homCycles F.toDGModule G.toDGModule 0, ∃ h ∈ gradedHom F.toDGModule F.toDGModule 1,
        homD F.toDGModule F.toDGModule 1 h = g.comp p' - AddMonoidHom.id F.toDGModule.carrier := by
  obtain ⟨g, hg, h, hh, e⟩ := exists_homD_eq_comp_sub_id p hsurj hinj
  have hbd : ∀ n, ∀ x ∈ F.toDGModule.boundaries n, p.1 x ∈ G.toDGModule.boundaries n := by
    rintro n _ ⟨w, hw, rfl⟩
    exact ⟨p.1 w, homCycles_zero_mem p hw, (homCycles_zero_d p w).symm⟩
  have hcyc : ∀ {M N : DGModule A} (q : homCycles M N 0) n, ∀ x ∈ M.cycles n, q.1 x ∈ N.cycles n :=
    fun q n x hx => ⟨homCycles_zero_mem q hx.1, (homCycles_zero_d q x).symm.trans
      ((congrArg q.1 hx.2).trans (map_zero q.1))⟩
  have hpg : ∀ n, ∀ z ∈ G.toDGModule.cycles n, p.1 (g z) - z ∈ G.toDGModule.boundaries n :=
    fun n z hz => ⟨h z, hh.1 hz.1, by
      have := DFunLike.congr_fun e z
      rwa [homD_apply, show G.toDGModule.d z = 0 from hz.2, map_zero, smul_zero, sub_zero]
        at this⟩
  refine ⟨g, hg, ⟨h, hh, e⟩, exists_homD_eq_comp_sub_id ⟨g, hg⟩ (fun n y hy => ?_)
    fun n x hx hgx => ?_⟩
  · refine ⟨p.1 y, hcyc p n y hy,
      hinj n _ (sub_mem (hcyc ⟨g, hg⟩ n _ (hcyc p n y hy)) hy) ?_⟩
    show p.1 (g (p.1 y) - y) ∈ _
    rw [map_sub]
    exact hpg n _ (hcyc p n y hy)
  · rw [← sub_sub_cancel (p.1 (g x)) x]
    exact sub_mem (hbd n _ hgx) (hpg n x hx)

end SemifreeModule

end DerivedGeometry

namespace DerivedGeometry.FreeGenerators

open DGModule DG

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A : CommDGAlgCat.{u} k} (G : FreeGenerators A)

/-- A semifree resolution of the differentials is homotopy equivalent to the semifree module of
differentials. -/
theorem exists_homotopyInverse_of_resolution {Q : SemifreeModule A.obj}
    (hQ : IsSemifreeResolution Q (differentials A)) :
    ∃ p ∈ homCycles Q.toDGModule G.differentialsModule.toDGModule 0,
      ∃ g ∈ homCycles G.differentialsModule.toDGModule Q.toDGModule 0,
        (∃ h ∈ gradedHom G.differentialsModule.toDGModule G.differentialsModule.toDGModule 1,
          homD G.differentialsModule.toDGModule G.differentialsModule.toDGModule 1 h =
            p.comp g - AddMonoidHom.id G.differentialsModule.toDGModule.carrier) ∧
        ∃ p' ∈ homCycles Q.toDGModule G.differentialsModule.toDGModule 0,
          ∃ h ∈ gradedHom Q.toDGModule Q.toDGModule 1,
            homD Q.toDGModule Q.toDGModule 1 h =
              g.comp p' - AddMonoidHom.id Q.toDGModule.carrier := by
  obtain ⟨f, hf, hiso⟩ := hQ
  let ψ := G.ofDifferentials.toLinearMap.toAddMonoidHom
  let p : homCycles Q.toDGModule G.differentialsModule.toDGModule 0 :=
    ⟨ψ.comp f, comp_mem_homCycles (add_zero 0)
      (SemifreeModule.mem_homCycles_of_hom G.ofDifferentials) hf⟩
  have hback : ∀ y, ψ (G.toDifferentials.toLinearMap y) = y := G.coordinates_combineD
  have hforth : ∀ y, G.toDifferentials.toLinearMap (ψ y) = y := G.combineD_coordinates
  refine ⟨p.1, p.2, SemifreeModule.exists_homotopyInverse p (fun n y hy => ?_)
    (fun n x hx hb => (hiso n).2 x hx ?_)⟩
  · obtain ⟨x, hx, hxy⟩ := (hiso n).1 (G.toDifferentials.toLinearMap y)
      ⟨G.toDifferentials.map_mem hy.1, (G.toDifferentials.map_d y).symm.trans
        ((congrArg G.toDifferentials.toLinearMap hy.2).trans (map_zero _))⟩
    refine ⟨x, hx, ?_⟩
    obtain ⟨z, hz, hzd⟩ := QuotientAddGroup.eq_iff_sub_mem.1 hxy
    refine ⟨ψ z, G.ofDifferentials.map_mem hz, ?_⟩
    show _ = ψ (f x) - y
    exact ((G.ofDifferentials.map_d z).symm.trans (congrArg ψ hzd)).trans
      ((map_sub ψ _ _).trans (congrArg (ψ (f x) - ·) (hback y)))
  · obtain ⟨z, hz, hzd⟩ := hb
    exact ⟨G.toDifferentials.toLinearMap z, G.toDifferentials.map_mem hz,
      (G.toDifferentials.map_d z).symm.trans
        ((congrArg G.toDifferentials.toLinearMap hzd).trans (hforth _))⟩

/-- A semifree resolution of the differentials maps onto the semifree module of differentials with
a right inverse up to homotopy. -/
theorem exists_retraction_of_resolution {Q : SemifreeModule A.obj}
    (hQ : IsSemifreeResolution Q (differentials A)) :
    ∃ p ∈ homCycles Q.toDGModule G.differentialsModule.toDGModule 0,
      ∃ g ∈ homCycles G.differentialsModule.toDGModule Q.toDGModule 0,
        ∃ h ∈ gradedHom G.differentialsModule.toDGModule G.differentialsModule.toDGModule 1,
          homD G.differentialsModule.toDGModule G.differentialsModule.toDGModule 1 h =
            p.comp g - AddMonoidHom.id G.differentialsModule.toDGModule.carrier :=
  let ⟨p, hp, g, hg, hr, _⟩ := G.exists_homotopyInverse_of_resolution hQ
  ⟨p, hp, g, hg, hr⟩

end DerivedGeometry.FreeGenerators
