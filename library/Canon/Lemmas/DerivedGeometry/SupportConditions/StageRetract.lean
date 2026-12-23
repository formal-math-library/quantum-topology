import Canon.Lemmas.DerivedGeometry.DGHom.Lifting
import Canon.Lemmas.DerivedGeometry.DGModule.FiniteCells
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.SupportConditions.ConeResolution

/-!
# Coherent modules through a union of submodules

Let a dg module that vanishes in large degrees be a union of submodules resolved in a class of
semifree modules closed under retracts up to homotopy.  A coherent module is homotopy equivalent
to one with finitely many generators in each degree, whose maps into the union factor through a
submodule.  So if the resolution of a module factors through the union up to homotopy, the
coherent module it resolves lies in the class.

## Main results

* `DerivedGeometry.SemifreeModule.exists_hom_homClass_eq`;
* `DerivedGeometry.SemifreeModule.prop_of_factors_through_union`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

open DGModule (quasiIsomorphisms homClass homCycleOfHom homComp homCycles homId homHomology)

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k}

/-- The class of a composite is the composite of the classes. -/
theorem homClass_comp {L M N : DGModule A} (f : L ⟶ M) (g : M ⟶ N) :
    homClass (homCycleOfHom (f ≫ g)) =
      homComp (add_zero 0) (homClass (homCycleOfHom g)) (homClass (homCycleOfHom f)) :=
  ((DGModule.homComp_homClass (add_zero 0) (homCycleOfHom g) (homCycleOfHom f)).trans
    (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)))).symm

/-- A class of degree zero is that of a map. -/
theorem exists_hom_homClass_eq {L M : DGModule A} (x : homHomology L M 0) :
    ∃ f : L ⟶ M, homClass (homCycleOfHom f) = x := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨⟨{ toFun := c.1
            map_add' := map_add c.1
            map_smul' := DGModule.gradedHom_zero_smul c.2.1 },
      fun {n x} hx => by simpa using c.2.1.1 hx, fun x => DGModule.map_d_eq c x⟩,
    congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))⟩

/-- Every map into a quasi-isomorphism's target factors through it up to homotopy. -/
theorem exists_comp_homClass_eq {F : SemifreeModule A} {V W : DGModule A} {p : V ⟶ W}
    (hp : quasiIsomorphisms A p) (f : F.toDGModule ⟶ W) :
    ∃ g : F.toDGModule ⟶ V, homClass (homCycleOfHom (g ≫ p)) = homClass (homCycleOfHom f) := by
  obtain ⟨y, hy⟩ := (F.homComp_bijective
    (DGModule.isQuasiIsoMap_of_homology (homCycleOfHom p) (fun n => (hp n).1) fun n => (hp n).2)
      0).2 (homClass (homCycleOfHom f))
  obtain ⟨g, rfl⟩ := exists_hom_homClass_eq y
  exact ⟨g, (homClass_comp g p).trans hy⟩

variable {R : CommDGAlgCat.{u} k}

/-- **A coherent module whose resolution factors through a union of submodules resolved in a class
closed under retracts lies in the class.** -/
theorem prop_of_factors_through_union [IsNoetherianRing (CommDGAlgCat.zeroHomology R)]
    (hR : ∀ e < 0, R.obj.deg e = ⊥) (hfin : ∀ n, (DGModule.self R.obj).HasFiniteHomology n)
    {Q : SemifreeModule R.obj → Prop}
    (hret : ∀ {L L' : SemifreeModule R.obj} (a : L.toDGModule ⟶ L'.toDGModule)
      (b : L'.toDGModule ⟶ L.toDGModule),
      homClass (homCycleOfHom (a ≫ b)) = homId L.toDGModule → Q L' → Q L)
    {W M : DGModule R.obj} {b : ℤ} (hb : ∀ m, b < m → ∀ x ∈ W.deg m, x = 0)
    (hstage : ∀ E : Finset W.carrier, ∃ (T : DGModule R.obj) (ι : T ⟶ W),
      Function.Injective ι.toLinearMap ∧
        (∀ m, ∀ x ∈ E, x ∈ W.deg m → ∃ t ∈ T.deg m, ι.toLinearMap t = x) ∧
        ∀ (L : SemifreeModule R.obj) (π : L.toDGModule ⟶ T), quasiIsomorphisms R.obj π → Q L)
    {c : SemifreeModule R.obj} (hc : c.toDGModule.IsCoherent) {q : c.toDGModule ⟶ M}
    (hq : quasiIsomorphisms R.obj q) (u : c.toDGModule ⟶ W) (ψ : W ⟶ M)
    (huψ : homClass (homCycleOfHom (u ≫ ψ)) = homClass (homCycleOfHom q)) : Q c := by
  classical
  obtain ⟨⟨a, b₁, hab⟩, hcfin⟩ := hc
  obtain ⟨F, hcells, hlow, g₀, hg₀, hiso⟩ := DGModule.exists_finiteCells_resolution hR hfin
    c.toDGModule (fun n hn => hab n (.inl hn)) hcfin
  obtain ⟨g, hg⟩ := exists_hom_homClass_eq (homClass ⟨g₀, hg₀⟩)
  have hgq : quasiIsomorphisms R.obj g := by
    let g' : F.toDGModule ⟶ c.toDGModule :=
      ⟨{ toFun := g₀
         map_add' := map_add g₀
         map_smul' := DGModule.gradedHom_zero_smul hg₀.1 },
        fun {n x} hx => by simpa using hg₀.1.1 hx, fun x => DGModule.map_d_eq ⟨g₀, hg₀⟩ x⟩
    exact DGModule.quasiIsomorphisms_of_homotopic (f := g') (fun n => ⟨fun y hy =>
        ((hiso n).1 y hy).imp fun x hx => ⟨hx.1, QuotientAddGroup.eq_iff_sub_mem.1 hx.2⟩,
        (hiso n).2⟩) (Eq.trans
      (congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl))) hg.symm)
  let S : Set F.basis := ⋃ d ∈ Finset.Icc a b, {i | F.degree i = d}
  have hS : S.Finite := Set.Finite.biUnion (Finset.Icc a b).finite_toSet fun d _ => hcells d
  let val : F.basis → W.carrier := fun i => (g ≫ u).toLinearMap (F.gen i).val
  obtain ⟨T, ι, hι, hrange, hTQ⟩ := hstage (hS.toFinset.image val)
  have hval : ∀ i, ∃ t ∈ T.deg (F.degree i), ι.toLinearMap t = val i := fun i => by
    have hdeg : val i ∈ W.deg (F.degree i) := (g ≫ u).map_mem (F.gen_mem i)
    by_cases hi : F.degree i ≤ b
    · refine hrange _ _ (Finset.mem_image_of_mem _ (hS.mem_toFinset.2 ?_)) hdeg
      exact Set.mem_biUnion (Finset.mem_Icc.2 ⟨hlow i, hi⟩) rfl
    · exact ⟨0, zero_mem _, (map_zero _).trans (hb _ (lt_of_not_ge hi) _ hdeg).symm⟩
  choose t ht hιt using hval
  let w : F.toDGModule ⟶ T := F.lift t ht fun i => hι (by
    rw [ι.map_d, hιt, F.d_apply_gen (g ≫ u) i]
    simp only [SemifreeModule.extend, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
      map_smul, hιt]
    rfl)
  have hw : w ≫ ι = g ≫ u := F.hom_ext fun i => by
    rw [DGModule.comp_apply, show w.toLinearMap (F.gen i).val = t i from F.lift_gen _ _ _ i, hιt]
  obtain ⟨L, π, hπ⟩ := DGModule.exists_semifree_resolution T
  obtain ⟨w', hw'⟩ := hπ.exists_lift w
  obtain ⟨v, hv⟩ := exists_comp_homClass_eq
    ((quasiIsomorphisms R.obj).comp_mem _ _ hgq hq) q
  obtain ⟨back, hback⟩ := exists_comp_homClass_eq hq (π ≫ ι ≫ ψ)
  refine hret (v ≫ w') back ?_ (hTQ L π hπ.quasiIsomorphisms)
  have hinj := (c.homComp_bijective
    (DGModule.isQuasiIsoMap_of_homology (homCycleOfHom q) (fun n => (hq n).1) fun n => (hq n).2)
      0).1
  have e : homClass (homCycleOfHom (((v ≫ w') ≫ back) ≫ q)) = homClass (homCycleOfHom q) := by
    rw [Category.assoc, homClass_comp (v ≫ w'), hback, ← homClass_comp,
      show (v ≫ w') ≫ π ≫ ι ≫ ψ = (v ≫ g) ≫ u ≫ ψ by
        simp only [Category.assoc]; rw [← Category.assoc w', hw', ← Category.assoc w, hw,
          Category.assoc],
      homClass_comp (v ≫ g), huψ, ← homClass_comp, Category.assoc, hv]
  refine hinj ?_
  show homComp (add_zero 0) (homClass (homCycleOfHom q)) _ = homComp (add_zero 0) _ (homId _)
  rw [← homClass_comp, e, show homId c.toDGModule = homClass (homCycleOfHom (𝟙 c.toDGModule)) from
    congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => rfl)), ← homClass_comp,
    Category.id_comp]

end DerivedGeometry.SemifreeModule
