import Canon.AlgebraicGeometry.DModule.Twisted.Gerbe
import Canon.Lemmas.ComplementaryLemmas.Crystal.Stack
import Canon.Lemmas.ComplementaryLemmas.LineStack.Band
import Canon.Lemmas.ComplementaryLemmas.LineStack.Lines

/-!
# The neutral crystalline gerbe
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme Pseudofunctor Bicategory

namespace ComplementaryLemmas.Crystal

variable {k : CommRingCat.{u}} {X : Scheme.{u}} {π : X ⟶ Spec k}
  {F : LocallyDiscrete (X.Crystalline π)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (L : LineStack F (crystallineStructurePresheaf X π))

include L in
/-- Invertible modules are locally isomorphic. -/
theorem exists_cover (T : X.Crystalline π) (x y : F.obj ⟨op T⟩) :
    ∃ S ∈ crystallineTopology X π T, ∀ ⦃Z : X.Crystalline π⦄ (f : Z ⟶ T), S.arrows f →
      Nonempty ((F.map f.op.toLoc).toFunctor.obj x ≅ (F.map f.op.toLoc).toFunctor.obj y) := by
  choose l n h using L.exists_notMem x
  choose l' n' h' using L.exists_notMem y
  have h1 : Presieve.ofArrows (fun _ : PUnit.{1} => T) (fun _ => 𝟙 T) ∈ covering X π T :=
    mem_covering_iff.2 ⟨fun p => ⟨⟨⟩, p, rfl⟩, fun _ => RingHom.Etale.containsIdentities _,
      fun _ => Ideal.map_id _⟩
  obtain ⟨ι, _, Z, α, q, p, hZ, hu⟩ := exists_refinement h1 (fun _ q => l q (n q) * l' q (n' q))
    fun _ q hq => (q.isPrime.mem_or_mem hq).elim (h q) (h' q)
  refine ⟨_, Precoverage.generate_mem_toGrothendieck hZ, ?_⟩
  rintro Z _ ⟨_, g, _, ⟨j⟩, rfl⟩
  let φ := ((crystallineStructurePresheaf X π).map (g ≫ p j ≫ 𝟙 T).op).hom
  have hu' : IsUnit (φ (l (q j) (n (q j)) * l' (q j) (n' (q j)))) := (hu j).map g.hom.ringHom.hom
  rw [map_mul] at hu'
  exact L.nonempty_iso_of_isGenerator (.of_isUnit (isUnit_of_mul_isUnit_left hu'))
    (.of_isUnit (isUnit_of_mul_isUnit_right hu'))

/-- A stack of invertible modules is a crystalline gerbe. -/
def gerbe : X.CrystallineGerbe π where
  F := F
  isStack := isStack L
  isGroupoid := L.isGroupoid
  band := L.band
  band_natural U E E' e a := L.aut_ext fun m => by
    refine (L.band_apply E' a m).trans (Eq.trans ?_ ((L.map_comp_apply e.inv _ m).trans
      (L.map_comp_apply _ _ _)).symm)
    refine Eq.symm ((congrArg ((L.sec U).map e.hom) (L.band_apply E a _)).trans
      ((map_smul ((L.sec U).map e.hom).hom _ _).trans (congrArg _ ?_)))
    exact (L.map_comp_apply _ _ _).symm.trans ((congrArg (fun g => (L.sec U).map g m)
      e.inv_hom_id).trans (ConcreteCategory.congr_hom ((L.sec U).map_id _) m))
  band_map f E a := Iso.ext (L.hom_ext fun m => (L.map_res f _ m).trans
    ((congrArg (L.res f E) (L.band_apply E a m)).trans ((L.res_smul f E _ m).trans
      (L.band_apply _ ((crystallineUnits X π).map f.op a) (L.res f E m)).symm)))
  locally_nonempty U := ⟨⊤, GrothendieckTopology.top_mem _ _, fun V _ _ =>
    ⟨(L.exists_obj (ModuleCat.of _ ((crystallineStructurePresheaf X π).obj (op V)))
      inferInstance).choose⟩⟩
  locally_connected := exists_cover L

end ComplementaryLemmas.Crystal
