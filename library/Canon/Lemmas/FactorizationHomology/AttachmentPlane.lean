/-
Attaching a disc to the plane along its end is isotopic to multiplying two discs.
-/
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.InfinityCat.OperadicNerveDegenerate
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.PrOperad.Simplices
import Canon.PrTensor.OperadObject

/-!
# The attachment of a disc to the plane

Along the identity of the plane, as a collar of the end `x = +∞`, the attaching embedding of two
planes in the plane is isotopic, by the straight path, to the multiplication of two discs.  So
every map to `PrTensor.PrOp k` sends the two to morphisms with isomorphic functors.

## Main results

* `FactorizationHomology.Mfld2Op.exists_path_attachHom_id`: the isotopy.
* `FactorizationHomology.nonempty_multi_iso_of_attach_plane`: the isomorphism of functors.
-/

universe u w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

namespace Mfld2Op

open IncreasingMap

/-- The embedding at the time `t` of the `i`th of two planes in the plane, between the attachment
along the identity and the two half-planes. -/
def planeMulComponent (t : unitInterval) :
    ∀ i : Fin 2, (withDisk (Surface.plane.{u} false)).2 i ⟶ Surface.plane.{u} false := fun i =>
  match i with
  | 0 => Surface.planeProd (mix t squeeze negExp) IncreasingMap.id
  | 1 => Surface.planeProd (mix t beyond exp) IncreasingMap.id

/-- At every time the images of the two planes are disjoint. -/
theorem planeMulComponent_ne (t : unitInterval) (i i' : Fin 2) (hii' : i < i')
    (x : (Surface.forget false).obj ((withDisk (Surface.plane.{u} false)).2 i))
    (x' : (Surface.forget false).obj ((withDisk (Surface.plane.{u} false)).2 i')) :
    (⟨0, (Surface.forget false).map (planeMulComponent t i) x⟩ :
      Σ j, (Surface.forget false).obj ((single (Surface.plane.{u} false)).2 j)) ≠
        ⟨0, (Surface.forget false).map (planeMulComponent t i') x'⟩ := by
  obtain ⟨rfl, rfl⟩ := Disk2Op.fin_two_lt hii'
  refine Fam.sigma_mk_ne fun e => ?_
  refine Set.disjoint_left.1 (Surface.disjoint_range_planeProd_of_fst
    (b := IncreasingMap.id) (b' := IncreasingMap.id) fun a b => ?_) ⟨x, rfl⟩ ⟨x', e.symm⟩
  exact ((mix_lt (t := t) (A := 2) (B := 0) (squeeze_lt a) (negExp_neg a)).trans
    (lt_mix (t := t) (A := 2) (B := 0) (two_lt_beyond b) (exp_pos b))).ne

/-- The morphism at the time `t` between the attachment along the identity of the plane and the
multiplication. -/
def planeMulHom (t : unitInterval) :
    withDisk (Surface.plane.{u} false) ⟶ single (Surface.plane.{u} false) :=
  Fam.Hom.ofIndexed (fun _ => 0) (planeMulComponent t)
    (fun _ => Surface.injective_forget_false_map _) (planeMulComponent_ne t)

/-- The morphisms `planeMulHom t` depend continuously on `t`. -/
theorem continuous_planeMulHom : Continuous planeMulHom.{u} :=
  Fam.Hom.continuous_ofIndexed (X := withDisk (Surface.plane.{u} false))
    (Y := single (Surface.plane.{u} false)) _ _ _ _ fun i => by
    fin_cases i
    · exact Surface.continuous_planeProd _ _ (continuous_mix squeeze negExp) continuous_snd
    · exact Surface.continuous_planeProd _ _ (continuous_mix beyond exp) continuous_snd

/-- The path starts at the attachment along the identity. -/
theorem planeMulHom_zero (hc : Surface.IsProperAtEnd (𝟙 (Surface.plane.{u} false))) :
    planeMulHom.{u} 0 = attachHom (𝟙 _) hc := by
  refine Subtype.ext (funext fun i => congrArg (fun m => (Sum.inr ⟨0, m⟩ :
    Fam.Component (withDisk (Surface.plane.{u} false)) (single (Surface.plane.{u} false)) i)) ?_)
  fin_cases i
  · change Surface.planeProd (mix 0 squeeze negExp) IncreasingMap.id =
      Surface.push (𝟙 _) hc squeeze fixesNonpos_squeeze
    rw [mix_zero]
    exact (Category.comp_id _).symm.trans
      ((Surface.comp_push _ hc squeeze fixesNonpos_squeeze).symm.trans (Category.id_comp _))
  · change Surface.planeProd (mix 0 beyond exp) IncreasingMap.id =
      Surface.planeProd beyond IncreasingMap.id ≫ 𝟙 _
    rw [mix_zero]
    exact (Category.comp_id _).symm

/-- Morphisms from two families with equal members and equal components have the same edge. -/
theorem edge_eq_of_members {G G' : Fin 2 → Surface.{u} false} (e : G = G')
    {F : @Quiver.Hom (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false)) _
      ⟨2, G⟩ (single (Surface.plane.{u} false))}
    {F' : @Quiver.Hom (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false)) _
      ⟨2, G'⟩ (single (Surface.plane.{u} false))}
    (h : ∀ i, HEq (F.1 i) (F'.1 i)) : edge F = edge F' := by
  subst e
  exact congrArg edge (Subtype.ext (funext fun i => eq_of_heq (h i)))

/-- The path ends at the multiplication of two discs. -/
theorem edge_planeMulHom_one :
    edge (planeMulHom.{u} 1) = edge Disk2Op.mulMap.toHom := by
  refine edge_eq_of_members (funext fun i => by fin_cases i <;> rfl) fun i => ?_
  fin_cases i
  · refine heq_of_eq (congrArg (fun m => (Sum.inr ⟨0, m⟩ :
      Fam.Component (withDisk (Surface.plane.{u} false)) (single (Surface.plane.{u} false)) 0)) ?_)
    change Surface.planeProd (mix 1 squeeze negExp) IncreasingMap.id = _
    rw [mix_one]
    rfl
  · refine heq_of_eq (congrArg (fun m => (Sum.inr ⟨0, m⟩ :
      Fam.Component (withDisk (Surface.plane.{u} false)) (single (Surface.plane.{u} false)) 1)) ?_)
    change Surface.planeProd (mix 1 beyond exp) IncreasingMap.id = _
    rw [mix_one]
    rfl

/-- The attachment of a disc to the plane along its identity is isotopic to a morphism with the
edge of the multiplication of two discs. -/
theorem exists_path_attachHom_id (hc : Surface.IsProperAtEnd (𝟙 (Surface.plane.{u} false))) :
    ∃ g, edge g = edge Disk2Op.mulMap.toHom ∧
      Nonempty (Path (attachHom (𝟙 (Surface.plane.{u} false)) hc) g) :=
  ⟨planeMulHom 1, edge_planeMulHom_one,
    ⟨{ toFun := planeMulHom
       continuous_toFun := continuous_planeMulHom
       source' := planeMulHom_zero hc
       target' := rfl }⟩⟩

end Mfld2Op

open PrTensor PrTensor.PrOp PrTensor.PrOp.Fam

/-- A map to `PrOp k` that sends the attachment along the identity of the plane to `f` and the
multiplication of two discs to `g` gives `f` and `g` isomorphic functors. -/
theorem nonempty_multi_iso_of_attach_plane {k : Type w} [CommRing k]
    (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) {A : Pr.{w, w, w+1} k}
    (hc : Surface.IsProperAtEnd (𝟙 (Surface.plane.{w + 1} false)))
    {f g : pair A A ⟶ single A}
    (hf : 𝔽.app _ (OperadicNerve.edge (Mfld2Op.attachHom (𝟙 _) hc)) = PrOp.edge f)
    (hg : 𝔽.app _ (OperadicNerve.edge Disk2Op.mulMap.toHom) = PrOp.edge g)
    (hpt : 𝔽.app _ (Mfld2Op.pt (Surface.plane.{w + 1} false)) = PrOp.pt A) :
    Nonempty (Hom.multi f ≅ Hom.multi g) := by
  obtain ⟨g', hg', ⟨γ⟩⟩ := Mfld2Op.exists_path_attachHom_id hc
  have h₀ : 𝔽.app _ (OperadicNerve.edge (𝟙 (Mfld2Op.single (Surface.plane.{w + 1} false)))) =
      PrOp.edge (𝟙 (single A)) := by
    exact (congrArg (𝔽.app _) (OperadicNerve.σ_zero_vertex _).symm).trans
      ((SSet.σ_naturality_apply 𝔽 0 _).trans
        ((congrArg ((PrOp.{w} k).σ 0) hpt).trans (PrOp.σ_zero_vertex _)))
  obtain ⟨-, ⟨φ⟩⟩ := (exists_two_simplex_iff_comp g (𝟙 (single A)) f).1
    ⟨𝔽.app _ (OperadicNerve.homotopy γ),
      ((SSet.δ_naturality_apply 𝔽 2 _).symm.trans
        (congrArg (𝔽.app _) ((OperadicNerve.δ_two_homotopy γ).trans hg'))).trans hg,
      ((SSet.δ_naturality_apply 𝔽 0 _).symm.trans
        (congrArg (𝔽.app _) (OperadicNerve.δ_zero_homotopy γ))).trans h₀,
      ((SSet.δ_naturality_apply 𝔽 1 _).symm.trans
        (congrArg (𝔽.app _) (OperadicNerve.δ_one_homotopy γ))).trans hf⟩
  exact ⟨Functor.isoWhiskerRight φ _⟩

end FactorizationHomology

end
