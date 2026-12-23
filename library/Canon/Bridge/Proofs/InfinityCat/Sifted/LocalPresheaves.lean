import Canon.Bridge.Proofs.InfinityCat.Presheaves.Colimits
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Corepresentable
import Canon.Bridge.Proofs.InfinityCat.Sifted.CorepresentedProducts
import Canon.Bridge.Proofs.InfinityCat.Sifted.ProductPresheaf
import Canon.Bridge.Proofs.InfinityCat.Sifted.Representables
import Canon.Bridge.Proofs.InfinityCat.Sifted.SpacesFiniteProducts
import Canon.Bridge.Proofs.InfinityCat.Sifted.UniversalElementEdges
import Canon.Lemmas.InfinityCat.LocalObjects.LocalEquivalence
import Canon.Lemmas.InfinityCat.LocalObjects.Precomposition

/-!
# The sifted cocompletion as a category of local objects

For a coproduct `a` of finitely many objects `b s` of `C` there is an edge of presheaves from the
coproduct of the presheaves corepresenting evaluation at the `b s` to the one corepresenting
evaluation at `a`.  A presheaf is local for these edges exactly when it turns the coproducts into
products; so the sifted cocompletion consists of the local objects of a small set of edges.
For a Yoneda embedding the source of each is the coproduct of a finite family of representable
presheaves and the target is representable.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10 (1).

## Main results

* `InfinityCat.IsCoproductEdge`: the shape of these edges.
* `InfinityCat.exists_edge_isOrth_iff_isColimitCocone`: the edge of one coproduct.
* `InfinityCat.exists_localSubcategory_eq_siftedCocompletion`: the small set of edges.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet
open InfinityCat.DiscreteDiagram (sset)
open InfinityFoundations (IsYonedaEmbedding)

noncomputable section

namespace InfinityCat

variable {C : SSet.{w + 1}} [Quasicategory C]

/-- An edge of presheaves from a coproduct of finitely many representable presheaves to a
representable one. -/
def IsCoproductEdge (j : C ⟶ SSet.presheaves.{w} C) (f : (SSet.presheaves.{w} C) _⦋1⦌) : Prop :=
  ∃ (n : ℕ) (p : sset (ULift.{w + 1} (Fin n)) ⟶ C)
    (u : sset (ULift.{w + 1} (Fin n)) ⊗ Δ[1] ⟶ SSet.presheaves.{w} C) (c : C _⦋0⦌),
      SSet.ι₀ ≫ u = p ≫ j ∧ IsColimitCocone u ((SSet.presheaves.{w} C).δ 1 f) ∧
        (SSet.presheaves.{w} C).δ 0 f = j.app _ c

/-- The edge of presheaves of a finite coproduct: it is orthogonal to the fat slice over a
presheaf exactly when the presheaf carries the coproduct to a product. -/
theorem exists_edge_isOrth_iff_isColimitCocone (hC : ∀ n, Small.{w} (C.obj n))
    {j : C ⟶ SSet.presheaves.{w} C} (hj : IsYonedaEmbedding j) {n : ℕ}
    {k : sset (ULift.{w + 1} (Fin n)) ⊗ Δ[1] ⟶ C.op.op} {a : C.op _⦋0⦌}
    (hk : IsColimitCocone k (opObjEquiv.symm a)) :
    ∃ f : (SSet.presheaves.{w} C) _⦋1⦌, IsCoproductEdge j f ∧
      ∀ z : (SSet.presheaves.{w} C) _⦋0⦌,
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ SSet.presheaves.{w} C))
          (SSet.yonedaEquiv.symm f)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ↔
        IsColimitCocone (k ≫ opFunctor.map (homOfVertex z))
          ((opFunctor.map (homOfVertex z)).app _ (opObjEquiv.symm a)) := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.op.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{w}.op := JoyalHorn.quasicategory_op
  let I := ULift.{w + 1} (Fin n)
  let T := SSet.presheaves.{w} C
  let b : I → C.op _⦋0⦌ := fun s => opObjEquiv ((SSet.ι₀ ≫ k).app (op ⦋0⦌) s)
  have htgt : ∀ s, (SSet.ι₁ ≫ k).app (op ⦋0⦌) s = opObjEquiv.symm a := fun s => by
    rw [hk.1, SSet.const_app_vertex]
  let ε : ∀ s, SSet.Edge (X := C.op) a (b s) := fun s =>
    unoppositeEdge (SSet.Edge.mk (MapEdge.component k rfl rfl s).edge
      (MapEdge.component k rfl rfl s).src_eq
      ((MapEdge.component k rfl rfl s).tgt_eq.trans (htgt s)))
  let g₀ : T ⟶ kanComplexNerve.{w} := SSet.evalAt _ a
  let g : I → (T ⟶ kanComplexNerve.{w}) := fun s => SSet.evalAt _ (b s)
  let α : I → (T ⊗ Δ[1] ⟶ kanComplexNerve.{w}) := fun s => evalAtEdge _ (ε s)
  have α₀ : ∀ s, ι₀ ≫ α s = g₀ := fun s => ι₀_evalAtEdge _ (ε s)
  have α₁ : ∀ s, ι₁ ≫ α s = g s := fun s => ι₁_evalAtEdge _ (ε s)
  obtain ⟨ηC, hηC, -⟩ := InfinityFoundations.exists_universalElements hj
  let r : T _⦋0⦌ := j.app _ (opObjEquiv a)
  let η₀ : SSet.Edge kanComplexNerve.point.{w} (g₀.app _ r) := ηC (opObjEquiv a)
  have hη₀ : IsUniversalArrow g₀ η₀ := hηC (opObjEquiv a)
  let x : I → T _⦋0⦌ := fun s => j.app _ (opObjEquiv (b s))
  let η : ∀ s, SSet.Edge kanComplexNerve.point.{w} ((g s).app _ (x s)) :=
    fun s => ηC (opObjEquiv (b s))
  have hη : ∀ s, IsUniversalArrow (g s) (η s) := fun s => hηC (opObjEquiv (b s))
  -- the coproduct of the corepresenting presheaves
  have hI : ∀ m, Small.{w} ((sset I).obj m) := fun m => inferInstanceAs (Small.{w} I)
  obtain ⟨kT, u, hkT₀, hkT⟩ := hasColimitsOfShape_of_hasSmallColimits
    (hasSmallColimits_presheaves C) hI (DiscreteDiagram.hom x)
  let y : I → T _⦋0⦌ := fun s => (SSet.ι₀ ≫ kT).app (op ⦋0⦌) s
  have hy : ∀ s, y s = x s := fun s => by
    simp only [y, hkT₀]
    exact DiscreteDiagram.hom_app_zero x s
  have hη' : ∀ s, ∃ η' : SSet.Edge kanComplexNerve.point.{w} ((g s).app _ (y s)),
      IsUniversalArrow (g s) η' := fun s => by
    rw [hy s]
    exact ⟨η s, hη s⟩
  choose η' hη' using hη'
  obtain ⟨l, hl⟩ := exists_edge_carrying α α₀ α₁ η₀ hη'
  obtain ⟨L⟩ := DiscreteDiagram.nonempty_isColimit_cofan hkT
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq
    (L.desc (Cofan.mk (Truncated.HomotopyCategory.mk (V := (truncation 2).obj T) r)
      fun s => Truncated.HomotopyCategory.homMk (l s).toTruncated))
  refine ⟨f.edge, ⟨n, DiscreteDiagram.hom fun s => opObjEquiv (b s), kT, opObjEquiv a, ?_, ?_,
    f.tgt_eq⟩, fun z => ?_⟩
  · exact hkT₀.trans (DiscreteDiagram.hom_ext fun s => by
      rw [DiscreteDiagram.hom_app_zero, NatTrans.comp_app, types_comp_apply,
        DiscreteDiagram.hom_app_zero])
  · rw [f.src_eq]; exact hkT
  refine (exists_edge_isOrth_iff hkT (fun s => DiscreteDiagram.leg hkT s) (fun _ => rfl)
    (fun _ => rfl) f l (fun s => (TwoCells.nonempty_compStruct_iff _ _ _).2 ?_) z).trans ?_
  · rw [hf]
    exact L.fac _ ⟨s⟩
  refine (forall_congr' fun M => bijective_constCls_comp_iff α α₀ α₁ hη₀ hη' hl M z).trans ?_
  -- families into the values and colimits of spaces
  have hB : HasColimitsOfShape (sset I) kanComplexNerve.{w}.op := by
    obtain ⟨_, _⟩ := finite_sset I
    exact hasFiniteCoproducts_kanComplexNerve_op.hasColimitsOfShape _
  let e : ∀ s, SSet.Edge (g₀.app _ z) ((g s).app _ z) := fun s =>
    MapEdge.component (α s) (α₀ s) (α₁ s) z
  have happ : (opFunctor.map (homOfVertex z)).app _ (opObjEquiv.symm a) =
      opObjEquiv.symm (g₀.app _ z) :=
    congrArg opObjEquiv.symm (evalAt_app_eq_homOfVertex a z).symm
  have c₁ : ι₁ ≫ k ≫ opFunctor.map (homOfVertex z) =
      SSet.const (opObjEquiv.symm (g₀.app _ z)) := by
    rw [← Category.assoc, hk.1, const_comp, happ]
  have hx : ∀ s : (sset I) _⦋0⦌, (ι₀ ≫ k ≫ opFunctor.map (homOfVertex z)).app _ s =
      opObjEquiv.symm ((g s).app _ z) := fun s =>
    congrArg opObjEquiv.symm (evalAt_app_eq_homOfVertex (b s) z).symm
  have he : ∀ s : (sset I) _⦋0⦌,
      (MapEdge.component (k ≫ opFunctor.map (homOfVertex z)) rfl rfl s).edge =
        (oppositeEdge (e s)).edge := fun s =>
    congrArg opObjEquiv.symm (component_evalAtEdge _ (ε s) z).symm
  rw [happ]
  constructor
  · intro h
    refine (isColimitCocone_iff_nonempty_isLimit_fan hB c₁ e hx he).2 ?_
    refine (isUniversalArrow_id kanComplexNerve.point.{w}).nonempty_isLimit_fan_map
      exists_isColimitCocone_const_point e fun M v => ?_
    obtain ⟨w₀, hw₀, hu⟩ := (Function.bijective_iff_existsUnique _).1 (h M)
      fun s => MapSpace.cls (v s)
    obtain ⟨v₀, rfl⟩ := exists_mapSpaceCls_eq w₀
    refine ⟨v₀, fun s => congrFun hw₀ s, fun w' hw' => hu _ (funext hw')⟩
  · intro h M
    refine (Function.bijective_iff_existsUnique _).2 fun v => ?_
    choose ψ hψ using fun s => exists_mapSpaceCls_eq (v s)
    obtain ⟨v₀, hv₀, hu⟩ := exists_unique_family_of_op e h hx he M ψ
    refine ⟨MapSpace.cls v₀, funext fun s => (hv₀ s).trans (hψ s), fun w hw => ?_⟩
    obtain ⟨w', rfl⟩ := exists_mapSpaceCls_eq w
    exact hu w' fun s => (congrFun hw s).trans (hψ s).symm

/-- The sifted cocompletion is the full subcategory on the local objects of a small set of edges,
each from a finite coproduct of representable presheaves to a representable one. -/
theorem exists_localSubcategory_eq_siftedCocompletion (hC : ∀ n, Small.{w} (C.obj n))
    {j : C ⟶ SSet.presheaves.{w} C} (hj : IsYonedaEmbedding j) :
    ∃ S : Set ((SSet.presheaves.{w} C) _⦋1⦌),
      Small.{w} S ∧ siftedCocompletion C = localSubcategory S ∧
        ∀ f ∈ S, IsCoproductEdge j f := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.op.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{w}.op := JoyalHorn.quasicategory_op
  let Idx := Σ n : ℕ, Σ a : C.op _⦋0⦌,
    {k : sset (ULift.{w + 1} (Fin n)) ⊗ Δ[1] ⟶ C.op.op // IsColimitCocone k (opObjEquiv.symm a)}
  choose f hfj hf using fun i : Idx => exists_edge_isOrth_iff_isColimitCocone hC hj i.2.2.2
  have : Small.{w} Idx := by
    have : Small.{w} (C.op _⦋0⦌) := hC _
    have (n : ℕ) (a : C.op _⦋0⦌) : Small.{w}
        {k : sset (ULift.{w + 1} (Fin n)) ⊗ Δ[1] ⟶ C.op.op //
          IsColimitCocone k (opObjEquiv.symm a)} := by
      have : ∀ d, Small.{w} (C.op.op.obj d) := fun d => hC d
      have : ∀ d, Small.{w} ((sset (ULift.{w + 1} (Fin n)) ⊗ Δ[1] : SSet.{w + 1}).obj d) :=
        fun d => small_obj_tensor (fun _ => inferInstanceAs (Small.{w} (ULift.{w + 1} (Fin n))))
          (small_obj_stdSimplex 1) d
      exact small_of_injective
        (f := fun k d x => k.1.app d x) fun k k' h => Subtype.ext (SSet.hom_ext fun d =>
          ConcreteCategory.hom_ext _ _ fun x => congrFun (congrFun h d) x)
    infer_instance
  refine ⟨Set.range f, small_range f, ?_, Set.forall_mem_range.2 hfj⟩
  rw [siftedCocompletion, localSubcategory]
  refine congrArg (fullSubcomplex _) (Set.ext fun z => ?_)
  refine Iff.trans ?_ (isLocalObject_iff_isOrth _ z).symm
  rw [Set.forall_mem_range]
  refine Iff.trans ?_ (forall_congr' fun i => (hf i z).symm)
  constructor
  · rintro hz ⟨n, a, k, hk⟩
    obtain ⟨_, _⟩ := finite_sset (ULift.{w + 1} (Fin n))
    exact PreservesFiniteCoproducts.preservesColimitsOfShape hz _ _ _ hk
  · intro h J _ _ q d hd
    obtain ⟨n, ⟨e⟩⟩ := DiscreteDiagram.exists_iso_sset_fin J
    have hd₁ : SSet.ι₁ ≫ coconeCylinder d = SSet.const (coconeApex d) := ι₁_coconeCylinder d
    have hk : IsColimitCocone (e.hom ▷ Δ[1] ≫ coconeCylinder d) (coconeApex d) := by
      rw [isColimitCocone_iff_isColimitCylinder,
        IsColimitCylinder.precomp_iff_rightAnodyne hd₁ e.hom (rightAnodyne.of_isIso _),
        ← isColimitCocone_iff_isColimitCylinder]
      exact isColimitCocone_of_sset hd
    have hd₂ : SSet.ι₁ ≫ coconeCylinder d ≫ opFunctor.map (homOfVertex z) =
        SSet.const ((opFunctor.map (homOfVertex z)).app _ (coconeApex d)) := by
      rw [← Category.assoc, hd₁, const_comp]
    rw [mapsToColimit_iff_isColimitCocone, isColimitCocone_iff_isColimitCylinder,
      ← IsColimitCylinder.precomp_iff_rightAnodyne hd₂ e.hom (rightAnodyne.of_isIso _),
      ← Category.assoc, ← isColimitCocone_iff_isColimitCylinder]
    exact h ⟨n, opObjEquiv (coconeApex d), _, hk⟩

end InfinityCat

end
