/-
Every function to the interval on a manifold has an algebra.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.Diagram
import Canon.Lemmas.ChainFactorization.CollarPreimages

/-!
# The algebra of a function to the interval

The preimages of disc-like subsets under a continuous function to `[-1, 1]` on a `B`-manifold, with
the structures restricted from it, are an algebra of that function.

## Main results

* `BManifold.exists_isCollarAlgebra`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set
open Topology.SnglrFam (SendsPoint HomSimplex)
open ChainFactorization (preimageFamilies preimageIncl preimagesTo restrictStructure)
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  (N : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)

/-- A function on the points as a function on the only member. -/
def onMember (f : C(Points N, ℝ)) : C((memberSpace N).space.carrier, ℝ) :=
  f.comp ⟨fun x => ⟨onlyMember N, x⟩,
    @continuous_sigmaMk (Fin (familyOf N.1).card)
      (fun i => ((familyOf N.1).mem i).space.carrier) _ (onlyMember N)⟩

/-- A point is one of the only member. -/
theorem exists_eq_point (p : Points N) : ∃ x, p = ⟨onlyMember N, x⟩ := by
  obtain ⟨i, x⟩ := p
  obtain rfl := eq_onlyMember N i
  exact ⟨x, rfl⟩

/-- The points that the morphism of families of an embedding reaches are those of its image. -/
theorem exists_sendsPoint_toMemberHom_iff {Y : SnglrInfty} (a : Y ⟶ memberSpace N)
    (x : (memberSpace N).space.carrier) :
    (∃ r, SendsPoint (toMemberHom N a) r (⟨onlyMember N, x⟩ : Points N)) ↔
      x ∈ Set.range fun y => a.1 (0, y) := by
  have e : ∀ i h, HomSimplex.map (toMemberHom N a) i (onlyMember N) h = a := fun _ _ =>
    Category.comp_id a
  constructor
  · rintro ⟨⟨i, y⟩, h, hy⟩
    rw [e i h] at hy
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨⟨(0 : Fin 1), y⟩, rfl, ?_⟩
    rw [e (0 : Fin 1) rfl]
    exact hy

/-- A collar-gluing of a `B`-manifold has an algebra. -/
theorem exists_isCollarAlgebra [IsManifoldProperty P] (f : C(Points N, ℝ))
    (hf : IsCollarGluing N f) :
    ∃ T d, IsCollarAlgebra N f T d := by
  let g := onMember N f
  have hg : ∀ x, g x ∈ Icc (-1 : ℝ) 1 := fun x => hf.1 _
  let T : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P :=
    restrictStructure (preimageFamilies hg) (fun F i => preimageIncl hg (F.down.2 i).2)
      (fun _ _ _ _ => Subtype.ext (funext fun _ => rfl)) (memberStructure N)
      fun F i => property_of_hom N (preimageIncl hg (F.down.2 i).2)
  let leg : Disc.single.{0} (Icc (-1 : ℝ) 1) ⋙ preimageFamilies hg ⟶
      (Functor.const _).obj (familyOf N.1) :=
    { app := fun U => toMemberHom N (preimageIncl hg U.down.2)
      naturality := fun U V a => by
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine SnglrFam.HomSimplex.ext' rfl fun i l h h' => ?_
        obtain rfl := eq_onlyMember N l
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        refine (SnglrFam.compMap_eq ((Disc.single _ ⋙ preimageFamilies hg).map a)
          (toMemberHom N (preimageIncl hg V.down.2))
          (i := (0 : Fin 1)) (j := (0 : Fin 1)) h rfl rfl).trans ?_
        exact Subtype.ext (funext fun z => rfl) }
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := exists_overDiagram N leg ⟨⟨∅,
    FactorizationHomology.IntervalOp.isDiscLike_empty _⟩⟩ (fun _ => rfl)
    fun U i => exists_index_toMemberHom N _ i
  refine ⟨T, d, hf, ChainFactorization.restrictStructure_proj _ _ _ _ _, ?_, fun U => ?_,
    ⟨nerveMap (preimageFamilies hg), rfl⟩, fun e he => ?_, hd₃⟩
  · refine hd₁.trans (Eq.trans ?_
      (ChainFactorization.restrictStructure_naturality _ _ _ _ _ _).symm)
    exact restrictStructure_congr rfl
      (fun U => heq_of_eq (funext fun i => legIncl_toMemberHom N _ i _)) _ _ _
  · obtain ⟨U, rfl⟩ := nerveEquiv.symm.surjective U
    rw [hd₂ U, Equiv.apply_symm_apply]
    ext p
    obtain ⟨x, rfl⟩ := exists_eq_point N p
    show (∃ r, SendsPoint (toMemberHom N (preimageIncl hg U.down.2)) r
      (⟨onlyMember N, x⟩ : Points N)) ↔ g x ∈ U.down.1
    refine (exists_sendsPoint_toMemberHom_iff N (preimageIncl hg U.down.2) x).trans
      ⟨?_, fun h => ?_⟩
    · rintro ⟨z, rfl⟩
      exact z.2
    · exact ⟨⟨x, h⟩, rfl⟩
  · obtain ⟨F, G, a, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hcover := (FactorizationHomology.IntervalOp.Fam.isCoCartesianEdge_mk₁_iff a).1 he
    suffices h : SnglrFam.IsExhaustive ((CoherentNerve.underlying
        ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁
          ((preimageFamilies hg).map a)))).map
        (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))) by
      rw [← nerveMap_app_mk₁] at h
      exact h
    refine Eq.mpr (congrArg SnglrFam.IsExhaustive
      (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)) fun ⟨j, y⟩ => ?_
    have hy : g y.1 ∈ G.mem j := y.2
    rw [hcover j] at hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hy
    obtain ⟨hij, hyi⟩ := Set.mem_iUnion.1 hi
    exact ⟨⟨i, ⟨y.1, hyi⟩⟩, hij, Subtype.ext rfl⟩

end BManifold

end
