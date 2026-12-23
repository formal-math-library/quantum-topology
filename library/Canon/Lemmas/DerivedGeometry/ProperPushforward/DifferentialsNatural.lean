import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DifferentialsClass
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSingleHomology

/-!
# Differentials in the first homology along diagrams of single modules

Let a diagram of single modules be given on a simplicial set with edges `z i ⟶ p i` sent to
coCartesian edges, along which the algebras look like the diagonal of `R i = H₀` at `p i` and the
module at `z i` has homology `R i` in degree zero.  The differentials of `R i` are then the
homology in degree one at `p i`, naturally in squares of edges that respect these data.

## Main results

* `DerivedGeometry.SemifreePair.exists_edge_of_compStruct`: triangles of single modules;
* `DerivedGeometry.exists_naturalDifferentialsEquiv`: the natural identification.
-/

universe u v

open CategoryTheory Opposite Simplicial SimplicialObject SimplicialCategory SSet InfinityCat
  CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] [Algebra ℚ k]

namespace SemifreePair

/-- A triangle of single modules joins the map of its long edge to the composite by an edge of
maps. -/
theorem exists_edge_of_compStruct {a b c : (singleModules k : SSet.{u + 1}) _⦋0⦌}
    {e₀₁ : SSet.Edge a b} {e₁₂ : SSet.Edge b c} {e₀₂ : SSet.Edge a c}
    (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    ∃ e : (@sHom (moduleTuples k).Obj _ _ (ofVertex a).tuple (ofVertex c).tuple) _⦋1⦌,
      (@sHom (moduleTuples k).Obj _ _ (ofVertex a).tuple (ofVertex c).tuple).δ 1 e =
          homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map (edgeMap e₀₂)) ∧
        (@sHom (moduleTuples k).Obj _ _ (ofVertex a).tuple (ofVertex c).tuple).δ 0 e =
          homEquiv' _ _ ((toTuples k ⋙ tupleConstantForms k).map
            (edgeMap e₀₁ ≫ edgeMap e₁₂)) :=
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exists_edge_of_triangle (t := t.simplex.1)
    ((congrArg Subtype.val t.d₂).trans (edge_edgeMap e₀₁).symm)
    ((congrArg Subtype.val t.d₀).trans (edge_edgeMap e₁₂).symm)
    ((congrArg Subtype.val t.d₁).trans (edge_edgeMap e₀₂).symm)

end SemifreePair

open SemifreePair

/-- **The differentials are the first homology, naturally.** -/
theorem exists_naturalDifferentialsEquiv {K : SSet.{u + 1}}
    (s : K ⟶ (singleModules k : SSet.{u + 1})) {ι : Type v} (p z : ι → K _⦋0⦌)
    (c : ∀ i, SSet.Edge (z i) (p i))
    (hc : ∀ i, IsCoCartesianEdge (moduleFamilyProj k) (s.app _ (c i).edge).1)
    (hY₁ : ∀ i, ∀ b ∈ (ofVertex (s.app _ (p i))).alg.1.obj.deg 1,
      (ofVertex (s.app _ (p i))).alg.1.obj.d b = 0 →
        ∃ b' ∈ (ofVertex (s.app _ (p i))).alg.1.obj.deg 2,
          (ofVertex (s.app _ (p i))).alg.1.obj.d b' = b)
    (hM : ∀ i, ∀ n < 0, (ofVertex (s.app _ (z i))).module.toDGModule.HomologyVanishes n)
    (hM₁ : ∀ i, (ofVertex (s.app _ (z i))).module.toDGModule.HomologyVanishes 1)
    (m : ∀ i, (ofVertex (s.app _ (z i))).module.toDGModule.homology 0)
    (hgen : ∀ i x, ∃ a : (ofVertex (s.app _ (z i))).alg.1.zeroHomology, a • m i = x)
    (hann : ∀ i (a : (ofVertex (s.app _ (z i))).alg.1.zeroHomology),
      a • m i = 0 ↔ zeroHomologyMap (algMap (edgeMap ((c i).map s))) a = 0)
    (l r : ∀ i, (ofVertex (s.app _ (p i))).alg.1.zeroHomology →ₐ[k]
      (ofVertex (s.app _ (z i))).alg.1.zeroHomology)
    (hl : ∀ i x, zeroHomologyMap (algMap (edgeMap ((c i).map s))) (l i x) = x)
    (hr : ∀ i x, zeroHomologyMap (algMap (edgeMap ((c i).map s))) (r i x) = x)
    (hlr : ∀ i, Function.Bijective (Algebra.TensorProduct.productMap (l i) (r i))) :
    ∃ ν : ∀ i, Ω[(ofVertex (s.app _ (p i))).alg.1.zeroHomology⁄k]
        ≃ₗ[(ofVertex (s.app _ (p i))).alg.1.zeroHomology]
          (ofVertex (s.app _ (p i))).module.toDGModule.homology 1,
      ∀ (i j : ι) (e : SSet.Edge (p i) (p j)) (ee : SSet.Edge (z i) (z j))
        (d : SSet.Edge (z i) (p j)),
        Nonempty (SSet.Edge.CompStruct (c i) e d) → Nonempty (SSet.Edge.CompStruct ee (c j) d) →
        (∀ x, zeroHomologyMap (algMap (edgeMap (ee.map s))) (l i x) =
          l j (zeroHomologyMap (algMap (edgeMap (e.map s))) x)) →
        (∀ x, zeroHomologyMap (algMap (edgeMap (ee.map s))) (r i x) =
          r j (zeroHomologyMap (algMap (edgeMap (e.map s))) x)) →
        (ringHomologyMapIn 0 (edgeMap (ee.map s))).map (m i) = m j →
        ∀ x, (ringHomologyMapIn 1 (edgeMap (e.map s))).map (ν i (KaehlerDifferential.D k _ x)) =
          ν j (KaehlerDifferential.D k _ (zeroHomologyMap (algMap (edgeMap (e.map s))) x)) := by
  have hf : ∀ i, DGModule.quasiIsomorphisms (ofVertex (s.app _ (p i))).alg.1.obj
      (DGModule.baseChangeLift (DGModuleOver.Hom.algHom (edgeMap ((c i).map s)))
        (DGModuleOver.Hom.map (edgeMap ((c i).map s)))) := fun i =>
    (isCoCartesianEdge_edge_proj_iff _).1 ((edge_edgeMap ((c i).map s)).symm ▸ hc i)
  choose ν hν using fun i => exists_differentialsEquiv (hf i)
    (IsSemifree.deg_eq_bot (ofVertex (s.app _ (z i))).alg.2)
    (IsSemifree.deg_eq_bot (ofVertex (s.app _ (p i))).alg.2) (hY₁ i) (hM i) (hM₁ i) (hgen i)
    (hann i) (l i) (r i) (hl i) (hr i) (hlr i)
  refine ⟨ν, fun i j e ee d ⟨t⟩ ⟨t'⟩ hle hre hme x => ?_⟩
  -- a representative of the class at `i`
  obtain ⟨m₀, hm₀⟩ := QuotientAddGroup.mk_surjective (m i)
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (r i x - l i x)
  have hφg : zeroHomologyMap (algMap (edgeMap ((c i).map s))) (r i x - l i x) = 0 := by
    rw [map_sub, hr, hl, sub_self]
  have hgm : g.1 • m₀.1 ∈ (ofVertex (s.app _ (z i))).module.toDGModule.boundaries 0 := by
    have h := (hann i _).2 hφg
    rw [← hg, ← hm₀] at h
    exact (QuotientAddGroup.eq_zero_iff
      (N := ((ofVertex (s.app _ (z i))).module.toDGModule.boundaries 0).addSubgroupOf
        ((ofVertex (s.app _ (z i))).module.toDGModule.cycles 0)) _).1 h
  obtain ⟨w, hw⟩ := exists_isConnecting (edgeMap ((c i).map s)) hgm
    ((SemifreeModule.toZeroHomology_mem_ker_iff _ g).1
      ((congrArg (zeroHomologyMap (algMap (edgeMap ((c i).map s)))) hg).trans hφg))
  have hwc := hw.mem_cycles m₀.2
  rw [hν i x g m₀ ⟨w, hwc⟩ hm₀ hg hw]
  -- transport along the two triangles
  obtain ⟨E, hE⟩ := exists_edge_of_compStruct (t.map s)
  obtain ⟨E', hE'⟩ := exists_edge_of_compStruct (t'.map s)
  have hcomp := congrArg (fun h => h.ring.hom (CommDGAlgCat.toZeroHomology _ g))
    (ringHomologyMap_edgeMap_comp (n := 0) (t.map s))
  have hcomp' := congrArg (fun h => h.ring.hom (CommDGAlgCat.toZeroHomology _ g))
    (ringHomologyMap_edgeMap_comp (n := 0) (t'.map s))
  have hφd : zeroHomologyMap (algMap (edgeMap (d.map s))) (r i x - l i x) = 0 := by
    rw [← hg]
    refine hcomp.symm.trans ?_
    show zeroHomologyMap (algMap (edgeMap (e.map s)))
      (zeroHomologyMap (algMap (edgeMap ((c i).map s))) (Ideal.Quotient.mk _ g)) = 0
    rw [hg, hφg, map_zero]
  have hd : IsConnecting (edgeMap (d.map s)) m₀.1 g.1
      (DGModuleOver.Hom.apply (edgeMap (e.map s)) w) :=
    (hw.comp (edgeMap (e.map s))).of_edge E (Or.inr hE) (hY₁ j) g.2 m₀.2
      ((SemifreeModule.toZeroHomology_mem_ker_iff _ g).1
        ((congrArg (zeroHomologyMap (algMap (edgeMap (d.map s)))) hg).trans hφd))
  have hcj : IsConnecting (edgeMap (ee.map s) ≫ edgeMap ((c j).map s)) m₀.1 g.1
      (DGModuleOver.Hom.apply (edgeMap (e.map s)) w) :=
    hd.of_edge E' (Or.inl hE') (hY₁ j) g.2 m₀.2
      ((SemifreeModule.toZeroHomology_mem_ker_iff _ g).1
        (hcomp'.trans ((congrArg (zeroHomologyMap (algMap (edgeMap (d.map s)))) hg).trans hφd)))
  have hje := hcj.of_comp
  let m' : (ofVertex (s.app _ (z j))).module.toDGModule.cycles 0 :=
    DGModule.cyclesMapAlong (algMap (edgeMap (ee.map s)))
      (DGModuleOver.Hom.map (edgeMap (ee.map s))) 0 m₀
  have hm' : (QuotientAddGroup.mk m' : (ofVertex (s.app _ (z j))).module.toDGModule.homology 0) =
      m j := by
    rw [← hme, ← hm₀]
    rfl
  refine (hν j _ (zeroCyclesMap (algMap (edgeMap (ee.map s))) g) m' ⟨_, hje.mem_cycles m'.2⟩
    hm' ?_ hje).symm
  show zeroHomologyMap (algMap (edgeMap (ee.map s))) (Ideal.Quotient.mk _ g) = _
  rw [hg, map_sub, hre, hle]

end DerivedGeometry
