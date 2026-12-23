/-
The image of the embedding of the empty surface under a map from surfaces to `PrOp k`.
-/
import Canon.FactorizationHomology.MarkedSurface
import Canon.Lemmas.FactorizationHomology.SurfaceInvariant
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveUnion
import Canon.Lemmas.PrOperad.Morphisms
import Canon.Lemmas.PrOperad.Object
import Canon.Lemmas.PrOperad.Simplices

/-!
# The image of the embedding of the empty surface

Let `𝔽` be a map from the ∞-category of surfaces to `PrTensor.PrOp k` over the nerve of pointed
finite sets.

* `FactorizationHomology.exists_sendsEmptyTo`: `𝔽` sends the embedding of the empty surface in
  every surface `T` to an object of a category, the value of `𝔽` on `T`.
* `FactorizationHomology.nonempty_iso_of_sendsEmptyTo`: the functor that `𝔽` gives on an
  embedding of `S` in `T` carries the object of `S` to the object of `T`, up to isomorphism.
* `FactorizationHomology.exists_functor_obj_iso_of_sendsEmptyTo_of_isEmpty`: the functor that
  `𝔽` gives on the embedding of an empty surface `E` in `S` carries the object of `E` to the
  object of `S`, up to isomorphism.
* `FactorizationHomology.isCoCartesianEdge_edge_ofEmpty_emptySurface`: the embedding of the
  empty surface in the empty surface is a coCartesian edge.
* `FactorizationHomology.exists_functor_obj_iso_of_sendsEmptyTo`: when `𝔽` is symmetric
  monoidal, the object of `S` is the image of the unit object of the unit category, the value
  of `𝔽` on an empty surface, under the functor that `𝔽` gives on the embedding of this empty
  surface in `S`.
-/

universe w

open CategoryTheory CategoryTheory.Limits Simplicial Opposite InfinityCat

namespace PrTensor

namespace PrOp

variable {k : Type w} [CommRing k]

/-- A vertex of `PrOp k` over the pointed set `⟨0⟩` is the vertex of the empty family. -/
theorem eq_vertex_empty_of_proj_app_eq (v : (PrOp.{w} k) _⦋0⦌)
    (h : (proj k).app _ v = InfinityCat.NFin.pt 0) : v = vertex (Fam.empty k) := by
  rw [proj_app_vertex] at h
  have h0 : (family v).1 = 0 := congrArg InfinityCat.FinPtd.card (nerveEquiv.symm.injective h)
  have key : ∀ X : PrOp.Fam.{w} k, X.1 = 0 → X = Fam.empty k := by
    rintro ⟨n, C⟩ (rfl : n = 0)
    exact congrArg (Sigma.mk 0) (funext fun i => i.elim0)
  exact (vertex_family v).symm.trans (congrArg vertex (key (family v) h0))

end PrOp

end PrTensor

namespace FactorizationHomology

open PrTensor

variable {k : Type w} [CommRing k] {s : Bool} {𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrOp.{w} k}

/-- A map over the nerve of pointed finite sets commutes with the structure maps on
simplices. -/
theorem proj_app_app (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w+1} s).2) {d : SimplexCategoryᵒᵖ}
    (x : (Mfld2Op.{w+1} s).1.obj d) :
    (PrOp.proj k).app d (𝔽.app d x) = (Mfld2Op.{w+1} s).2.app d x :=
  congrArg (fun φ : (Mfld2Op.{w+1} s).1 ⟶ NFin.{w+2} => φ.app d x) h𝔽

/-- The origin of the image of the edge of a morphism of families of surfaces is the image of
the vertex of its source. -/
theorem δ_one_app_edge (𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrOp.{w} k)
    {X Y : OperadicNerve.Fam (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s)}
    (f : X ⟶ Y) :
    (PrOp.{w} k).δ 1 (𝔽.app _ (OperadicNerve.edge f)) = 𝔽.app _ (OperadicNerve.vertex X) :=
  (SSet.δ_naturality_apply 𝔽 1 (OperadicNerve.edge f)).symm.trans
    (congrArg (𝔽.app _) (OperadicNerve.δ_one_edge f))

/-- The end of the image of the edge of a morphism of families of surfaces is the image of the
vertex of its target. -/
theorem δ_zero_app_edge (𝔽 : (Mfld2Op.{w+1} s).1 ⟶ PrOp.{w} k)
    {X Y : OperadicNerve.Fam (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s)}
    (f : X ⟶ Y) :
    (PrOp.{w} k).δ 0 (𝔽.app _ (OperadicNerve.edge f)) = 𝔽.app _ (OperadicNerve.vertex Y) :=
  (SSet.δ_naturality_apply 𝔽 0 (OperadicNerve.edge f)).symm.trans
    (congrArg (𝔽.app _) (OperadicNerve.δ_zero_edge f))

/-- The value of `𝔽` on `S` is `M` when `𝔽` sends the embedding of the empty surface in `S` to
an object of `M`. -/
theorem SendsEmptyTo.app_pt {S : Surface.{w+1} s} {M : Pr.{w, w, w+1} k} {O : M.carrier}
    (h : SendsEmptyTo 𝔽 S M O) : 𝔽.app _ (Mfld2Op.pt S) = PrOp.pt M := by
  have h₀ := congrArg ((PrOp.{w} k).δ 0) h
  rw [PrOp.δ_zero_edge, ← SSet.δ_naturality_apply] at h₀
  refine Eq.trans (congrArg (𝔽.app (op ⦋0⦌)) ?_) h₀
  exact (OperadicNerve.pt_eq_vertex _).trans (OperadicNerve.δ_zero_edge _).symm

/-- A map from surfaces to `PrOp k` over the nerve of pointed finite sets sends the embedding
of the empty surface in every surface `T` to an object of a category. -/
theorem exists_sendsEmptyTo (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w+1} s).2)
    (T : Surface.{w+1} s) : ∃ (N : Pr.{w, w, w+1} k) (P : N.carrier), SendsEmptyTo 𝔽 T N P := by
  let e := OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty
    (OperadicNerve.Fam.singleObj (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s) T))
  have h1 : (PrOp.{w} k).δ 1 (𝔽.app _ e) = PrOp.vertex (PrOp.Fam.empty k) :=
    (δ_one_app_edge 𝔽 _).trans (PrOp.eq_vertex_empty_of_proj_app_eq _
      ((proj_app_app h𝔽 _).trans (OperadicNerve.proj_app_vertex _)))
  obtain ⟨N, h0⟩ : ∃ N : Pr.{w, w, w+1} k,
      (PrOp.{w} k).δ 0 (𝔽.app _ e) = PrOp.vertex (PrOp.Fam.single N) := by
    obtain ⟨N, hN⟩ := PrOp.exists_eq_vertex_single_of_proj_app_eq
      (𝔽.app _ (OperadicNerve.vertex (OperadicNerve.Fam.singleObj _ _ T)))
      ((proj_app_app h𝔽 _).trans (OperadicNerve.proj_app_vertex _))
    exact ⟨N, (δ_zero_app_edge 𝔽 _).trans hN⟩
  obtain ⟨X, Y, f, hf⟩ : ∃ (X Y : PrOp.Fam.{w} k) (f : X ⟶ Y), PrOp.edge f = 𝔽.app _ e :=
    ⟨_, _, PrOp.hom _, PrOp.edge_hom _⟩
  rw [← hf, PrOp.δ_one_edge] at h1
  rw [← hf, PrOp.δ_zero_edge] at h0
  obtain rfl : X = PrOp.Fam.empty k := PrOp.vertex_injective h1
  obtain rfl : Y = PrOp.Fam.single N := PrOp.vertex_injective h0
  exact ⟨N, PrOp.Fam.Hom.toObj f, hf.symm.trans (congrArg PrOp.edge
    (PrOp.Fam.Hom.ofObj_toObj f).symm)⟩

/-- The functor that `𝔽` gives on an embedding `g` of a surface `S` in a surface `T` carries
the object to which `𝔽` sends the empty surface in `S` to the object to which it sends the
empty surface in `T`, up to isomorphism. -/
theorem nonempty_iso_of_sendsEmptyTo {S T : Surface.{w+1} s} {M N : Pr.{w, w, w+1} k}
    {O : M.carrier} {P : N.carrier}
    (g : OperadicNerve.Fam.singleObj _ _ S ⟶ OperadicNerve.Fam.singleObj _ _ T)
    (G : PrOp.Fam.single M ⟶ PrOp.Fam.single N)
    (hg : 𝔽.app _ (OperadicNerve.edge g) = PrOp.edge G)
    (hO : SendsEmptyTo 𝔽 S M O) (hP : SendsEmptyTo 𝔽 T N P) :
    Nonempty ((PrOp.Fam.Hom.toFunctor G).obj O ≅ P) := by
  let τ : (Mfld2Op.{w+1} s).1 _⦋2⦌ := OperadicNerve.triangle
    (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ S)) g (Path.refl _)
  have h2 : (PrOp.{w} k).δ 2 (𝔽.app _ τ) = PrOp.edge (PrOp.Fam.Hom.ofObj O) := by
    rw [← SSet.δ_naturality_apply]
    exact (congrArg (𝔽.app _) (OperadicNerve.δ_two_triangle _ _ _)).trans hO
  have h0 : (PrOp.{w} k).δ 0 (𝔽.app _ τ) = PrOp.edge G := by
    rw [← SSet.δ_naturality_apply]
    exact (congrArg (𝔽.app _) (OperadicNerve.δ_zero_triangle _ _ _)).trans hg
  have h1 : (PrOp.{w} k).δ 1 (𝔽.app _ τ) = PrOp.edge (PrOp.Fam.Hom.ofObj P) := by
    rw [← SSet.δ_naturality_apply]
    refine (congrArg (𝔽.app _) ((OperadicNerve.δ_one_triangle _ _ _).trans ?_)).trans hP
    exact congrArg OperadicNerve.edge (OperadicNerve.Fam.Hom.eq_ofEmpty _)
  obtain ⟨-, ⟨e⟩⟩ := (PrOp.exists_two_simplex_iff_comp _ _ _).1 ⟨_, h2, h0, h1⟩
  exact ⟨((Pi.eval (fun _ : Fin 1 => N.carrier) 0).mapIso (e.app fun i => i.elim0)).symm⟩

/-- Let `𝔽` be a map over the nerve of pointed finite sets that sends the embedding of the empty
surface in an empty surface `E` to the object `u` of `V`, and in `S` to the object `O` of `M`.
Then there is a cocontinuous linear functor `G` from `V` to `M` such that `𝔽` sends the
embedding of `E` in `S` to `G`, and `G` sends `u` to an object isomorphic to `O`. -/
theorem exists_functor_obj_iso_of_sendsEmptyTo_of_isEmpty
    (h𝔽 : 𝔽 ≫ PrOp.proj k = (Mfld2Op.{w+1} s).2) {E S : Surface.{w+1} s} (hE : IsEmpty E)
    {V M : Pr.{w, w, w+1} k} {u : V.carrier} {O : M.carrier} (hu : SendsEmptyTo 𝔽 E V u)
    (hO : SendsEmptyTo 𝔽 S M O) :
    ∃ (g : OperadicNerve.Fam.singleObj _ _ E ⟶ OperadicNerve.Fam.singleObj _ _ S)
      (G : V.carrier ⥤ M.carrier)
      (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G),
      𝔽.app _ (OperadicNerve.edge g) = PrOp.edge (PrOp.Fam.Hom.ofFunctor G hG) ∧
        Nonempty (G.obj u ≅ O) := by
  obtain ⟨⟨⟨g₀⟩, -⟩⟩ := Surface.nonempty_unique_hom_of_isEmpty E S
  have hlt : ∀ {i i' : Fin 1}, ¬ i < i' := by omega
  let g : OperadicNerve.Fam.singleObj (Surface.forget.{w+1} s) (Surface.continuous_comp.{w+1} s) E ⟶
      OperadicNerve.Fam.singleObj _ _ S :=
    OperadicNerve.Fam.Hom.ofIndexed (fun _ => 0) (fun _ => g₀)
      (fun _ => Surface.injective_forget_map _) (fun _ _ h => absurd h hlt)
  have h₁ : (PrOp.{w} k).δ 1 (𝔽.app _ (OperadicNerve.edge g)) = PrOp.pt V :=
    (δ_one_app_edge 𝔽 g).trans
      ((congrArg (𝔽.app _) (OperadicNerve.pt_eq_vertex _).symm).trans hu.app_pt)
  have h₀ : (PrOp.{w} k).δ 0 (𝔽.app _ (OperadicNerve.edge g)) = PrOp.pt M :=
    (δ_zero_app_edge 𝔽 g).trans
      ((congrArg (𝔽.app _) (OperadicNerve.pt_eq_vertex _).symm).trans hO.app_pt)
  have hp : (PrOp.proj k).app (op ⦋1⦌) (𝔽.app _ (OperadicNerve.edge g)) =
      (NFin.{w + 2}).σ 0 (NFin.pt 1) :=
    (proj_app_app h𝔽 _).trans ((OperadicNerve.proj_app_edge g).trans ((congrArg
      (fun α => ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} 1) (X₁ := FinPtd.of 1) α)
      (funext fun i => congrArg some (Subsingleton.elim (0 : Fin 1) i))).trans
      (nerve.σ_zero_nerveEquiv_symm (FinPtd.of.{w + 2} 1)).symm))
  obtain ⟨G, hG, hg⟩ := PrOp.exists_edge_ofFunctor_eq _ h₁ h₀ hp
  refine ⟨g, G, hG, hg, ?_⟩
  obtain ⟨e⟩ := nonempty_iso_of_sendsEmptyTo g (PrOp.Fam.Hom.ofFunctor G hG) hg hu hO
  exact ⟨(eqToIso (congrArg (fun F : V.carrier ⥤ M.carrier => F.obj u)
    (PrOp.Fam.Hom.toFunctor_ofFunctor G hG).symm)).trans e⟩

variable (s) in
/-- The empty surface: the empty open subset of the plane. -/
noncomputable abbrev emptySurface : Surface.{w+1} s := (Surface.plane.{w+1} s).restrict ⊥

/-- The empty surface has no points. -/
instance : IsEmpty (emptySurface.{w} s) :=
  inferInstanceAs (IsEmpty ((Surface.plane.{w+1} s).restrict ⊥))

variable (s) in
/-- The embedding of the empty surface in the empty surface, a morphism from the empty family,
is a coCartesian edge of the ∞-category of surfaces: the empty surface is the unit. -/
theorem isCoCartesianEdge_edge_ofEmpty_emptySurface :
    IsCoCartesianEdge (Mfld2Op.{w+1} s).2 (OperadicNerve.edge
      (OperadicNerve.Fam.Hom.ofEmpty (OperadicNerve.Fam.singleObj _ _ (emptySurface.{w} s)))) :=
  OperadicNerve.isCoCartesianEdge_edge_of_isEmpty (inferInstance : IsEmpty (emptySurface.{w} s))
    (fun Z => Surface.nonempty_unique_hom_of_isEmpty (emptySurface.{w} s) Z) _

/-- Let `𝔽` be a symmetric monoidal functor that sends the embedding of the empty surface in
`S` to the object `O` of `M`.  Then there are a category `V` with an object `u` whose edge
from the empty family is coCartesian, so that `V` is a unit of the locally presentable linear
categories and `u` is its unit object, an empty surface `E` and a cocontinuous linear functor
`G` from `V` to `M` such that `𝔽` sends the embedding of `E` in `S` to `G`, and `G` sends `u`
to an object isomorphic to `O`. -/
theorem exists_functor_obj_iso_of_sendsEmptyTo
    (h𝔽 : IsSymMonFunctor (Mfld2Op.{w+1} s).2 (PrOp.proj k) 𝔽) {S : Surface.{w+1} s}
    {M : Pr.{w, w, w+1} k} {O : M.carrier} (hO : SendsEmptyTo 𝔽 S M O) :
    ∃ (V : Pr.{w, w, w+1} k) (u : V.carrier) (E : Surface.{w+1} s) (_ : IsEmpty E)
      (g : OperadicNerve.Fam.singleObj _ _ E ⟶ OperadicNerve.Fam.singleObj _ _ S)
      (G : V.carrier ⥤ M.carrier)
      (hG : G.Additive ∧ G.Linear k ∧ PreservesColimitsOfSize.{w, w} G),
      IsCoCartesianEdge (PrOp.proj k) (PrOp.edge (PrOp.Fam.Hom.ofObj u)) ∧
        𝔽.app _ (OperadicNerve.edge g) = PrOp.edge (PrOp.Fam.Hom.ofFunctor G hG) ∧
        Nonempty (G.obj u ≅ O) := by
  obtain ⟨V, u, hu⟩ := exists_sendsEmptyTo h𝔽.1 (emptySurface.{w} s)
  have hu' : IsCoCartesianEdge (PrOp.proj k) (PrOp.edge (PrOp.Fam.Hom.ofObj u)) := by
    have h' := h𝔽.2 _ (isCoCartesianEdge_edge_ofEmpty_emptySurface.{w} s)
    rwa [show 𝔽.app _ (OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty
      (OperadicNerve.Fam.singleObj _ _ (emptySurface.{w} s)))) = _ from hu] at h'
  obtain ⟨g, G, hG, hg, e⟩ :=
    exists_functor_obj_iso_of_sendsEmptyTo_of_isEmpty h𝔽.1 inferInstance hu hO
  exact ⟨V, u, emptySurface.{w} s, inferInstance, g, G, hG, hu', hg, e⟩

end FactorizationHomology
