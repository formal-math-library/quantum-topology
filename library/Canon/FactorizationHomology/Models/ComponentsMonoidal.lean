import Canon.FactorizationHomology.Models.Components
import Canon.Lemmas.InfinityCat.CoCartesianThree

/-!
# Connected components as a symmetric monoidal functor

The set of connected components of a disjoint union of spaces is the disjoint union of the
sets of connected components.  So the map of connected components from `MfldOp n` to the nerve
of the finite families of types, a symmetric monoidal ∞-category that is not a poset, is a
symmetric monoidal functor, and so is its restriction to disks.

The proof is formal.  An edge `e` of `MfldOp n` that is coCartesian over the nerve of pointed
finite sets is compared with the edge of the morphism from its source family to the family of
disjoint unions along the same map of pointed sets: the universal property of `e` in
dimensions `2` and `3` gives a morphism back and shows that it is inverse to the canonical
comparison morphism after passing to connected components.

## Main results

* `FactorizationHomology.MfldOp.Fam.existsUnique_componentsMap_pushHom`: a component of a
  disjoint union is a component of exactly one of its members.
* `FactorizationHomology.isCoCartesianEdge_components_app`: the map of connected components
  sends coCartesian edges to coCartesian edges, along any map to `MfldOp n` through which
  disjoint unions and certain `2`-simplices lift.
* `FactorizationHomology.isSymMonFunctor_components`,
  `FactorizationHomology.isSymMonFunctor_ι_comp_components`: the map of connected components
  and its restriction to disks are symmetric monoidal functors.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat

namespace InfinityCat.TypeFam

/-- The composite of a morphism of families of types whose partial map is a bijection onto the
disjoint union of its target with an isomorphism has a partial map that is a bijection onto
the disjoint union of its target. -/
theorem existsUnique_comp_of_inverse {X P Y : TypeFam} (p : X ⟶ P) (q : P ⟶ Y) (b : Y ⟶ P)
    (hp : ∀ z : P.total, ∃! x, p.1.2 x = some z) (h₁ : q ≫ b = 𝟙 P) (h₂ : b ≫ q = 𝟙 Y)
    (y : Y.total) : ∃! x, (p ≫ q).1.2 x = some y := by
  have hb : (b.1.2 y).bind q.1.2 = some y := congrArg (fun f : Y ⟶ Y => f.1.2 y) h₂
  obtain ⟨z, hz, hqz⟩ := Option.bind_eq_some_iff.1 hb
  obtain ⟨x, hx, hx'⟩ := hp z
  refine ⟨x, ?_, fun x' hx'' => hx' x' ?_⟩
  · change (p.1.2 x).bind q.1.2 = some y
    rw [hx]
    exact hqz
  · change (p.1.2 x').bind q.1.2 = some y at hx''
    obtain ⟨z', hz', hqz'⟩ := Option.bind_eq_some_iff.1 hx''
    have hq : (q.1.2 z').bind b.1.2 = some z' := congrArg (fun f : P ⟶ P => f.1.2 z') h₁
    rw [hqz'] at hq
    have hzz : z = z' := Option.some.inj (hz.symm.trans hq)
    change p.1.2 x' = some z
    rw [hzz]
    exact hz'

end InfinityCat.TypeFam

namespace FactorizationHomology

/-- The component of a point of a disjoint union of spaces, as a component of the member that
contains the point, depends only on the component of the point in the disjoint union. -/
theorem sigma_mk_eq_of_connectedComponents_mk_eq {ι : Type*} {Z : ι → Type*}
    [∀ i, TopologicalSpace (Z i)] {a b : Σ i, Z i}
    (h : (ConnectedComponents.mk a : ConnectedComponents (Σ i, Z i)) = ConnectedComponents.mk b) :
    (⟨a.1, ConnectedComponents.mk a.2⟩ : Σ i, ConnectedComponents (Z i)) =
      ⟨b.1, ConnectedComponents.mk b.2⟩ := by
  have hc : Continuous fun a : Σ i, Z i =>
      (⟨a.1, ConnectedComponents.mk a.2⟩ : Σ i, ConnectedComponents (Z i)) :=
    continuous_sigma fun i => continuous_sigmaMk.comp ConnectedComponents.continuous_coe
  exact congrArg hc.connectedComponentsLift h

namespace MfldOp.Fam

variable {n : ℕ}

/-- The partial map of components of the morphism from a family to the family of its disjoint
unions along a map of pointed sets is a bijection onto the components of the disjoint unions:
a component of a disjoint union is a component of exactly one of its members. -/
theorem existsUnique_componentsMap_pushHom (X : MfldOp.Fam.{0} n) {l : ℕ}
    (α : Fin X.1 → Option (Fin l)) (z : (componentsObj (push X α)).total) :
    ∃! x, componentsMap (pushHom X α) x = some z := by
  obtain ⟨j, c⟩ := z
  obtain ⟨⟨⟨i, hi⟩, a⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  have key : ∀ (i' : Fin X.1) (hi' : α i' = some j) (a' : X.2 i'),
      componentsMap (pushHom X α) ⟨i', ConnectedComponents.mk a'⟩ =
        some ⟨j, ConnectedComponents.mk ⟨⟨i', hi'⟩, a'⟩⟩ := fun i' hi' a' =>
    (componentsMap_mk (pushHom X α) i' a').trans
      (congrArg (push X α).componentOpt (pushHom_map_apply X α hi' a'))
  refine ⟨⟨i, ConnectedComponents.mk a⟩, key i hi a, ?_⟩
  rintro ⟨i', c'⟩ h
  obtain ⟨a', rfl⟩ := ConnectedComponents.surjective_coe c'
  have hi' : α i' = some j := by
    have h1 := componentsMap_map_fst (pushHom X α) ⟨i', ConnectedComponents.mk a'⟩
    rw [h] at h1
    exact h1.symm
  rw [key i' hi' a'] at h
  have h2 : (ConnectedComponents.mk (⟨⟨i', hi'⟩, a'⟩ : Σ i : {i // α i = some j}, X.2 i) :
      ConnectedComponents (Σ i : {i // α i = some j}, X.2 i)) =
      ConnectedComponents.mk ⟨⟨i, hi⟩, a⟩ := by
    have h3 := Option.some.inj h
    exact eq_of_heq (Sigma.mk.inj h3).2
  have h4 : (⟨⟨i', hi'⟩, ConnectedComponents.mk a'⟩ :
      Σ i : {i // α i = some j}, ConnectedComponents (X.2 i)) =
      ⟨⟨i, hi⟩, ConnectedComponents.mk a⟩ := sigma_mk_eq_of_connectedComponents_mk_eq h2
  exact congrArg (fun p : Σ i : {i // α i = some j}, ConnectedComponents (X.2 i) =>
    (⟨p.1.1, p.2⟩ : (componentsObj X).total)) h4

end MfldOp.Fam

namespace MfldOp

variable {n : ℕ}

/-- The map of connected components sends the simplex of a chain of composable morphisms of
families of manifolds to the chain of the morphisms of the families of sets of components. -/
theorem components_app_ofNerve_app {d : ℕ} (x : ComposableArrows (MfldOp.Fam.{0} n) d) :
    (components n).app (op ⦋d⦌) ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋d⦌) x) =
      x ⋙ MfldOp.Fam.componentsFunctor n :=
  CoherentNerve.toNerveApp_ofOrderFunctor (MfldOp.Fam.isConstantOnEdges_componentsFunctor n) d x

/-- The face opposite to the last vertex of the simplex of a chain of two morphisms of
families is the edge of the first morphism. -/
theorem δ_two_ofNerve_app_mk₂ {X Y Z : MfldOp.Fam.{0} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (MfldOp.{0} n).δ 2 ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋2⦌)
        (ComposableArrows.mk₂ f g)) =
      (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)) (2 : Fin 3)
    (ComposableArrows.mk₂ f g)).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq f g))

/-- The face opposite to the middle vertex of the simplex of a chain of two morphisms of
families is the edge of their composite. -/
theorem δ_one_ofNerve_app_mk₂ {X Y Z : MfldOp.Fam.{0} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (MfldOp.{0} n).δ 1 ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋2⦌)
        (ComposableArrows.mk₂ f g)) =
      (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g)) :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)) (1 : Fin 3)
    (ComposableArrows.mk₂ f g)).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq f g))

/-- The structure map sends the simplex of a chain of two morphisms of families to the chain
of their index maps. -/
theorem proj_app_ofNerve_app_mk₂ {X Y Z : MfldOp.Fam.{0} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (proj n).app (op ⦋2⦌) ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋2⦌)
        (ComposableArrows.mk₂ f g)) =
      ComposableArrows.mk₂ (X₀ := FinPtd.of X.1) (X₁ := FinPtd.of Y.1) (X₂ := FinPtd.of Z.1)
        (MfldOp.Fam.Hom.index f) (MfldOp.Fam.Hom.index g) :=
  (proj_app_ofNerve_app (ComposableArrows.mk₂ f g)).trans
    (nerveMap_app_mk₂ (MfldOp.Fam.indexFunctor n) f g)

/-- The map of connected components sends the edge of a morphism of families to the edge of
the morphism of the families of sets of components. -/
theorem components_app_edge {X Y : MfldOp.Fam.{0} n} (f : X ⟶ Y) :
    (components n).app (op ⦋1⦌) ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((MfldOp.Fam.componentsFunctor n).map f) :=
  (components_app_ofNerve_app (ComposableArrows.mk₁ f)).trans
    (CoherentNerve.mk₁_comp f (MfldOp.Fam.componentsFunctor n))

/-- The map of connected components sends the simplex of a chain of two morphisms of families
to the chain of the two morphisms of the families of sets of components. -/
theorem components_app_ofNerve_app_mk₂ {X Y Z : MfldOp.Fam.{0} n} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (components n).app (op ⦋2⦌) ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋2⦌)
        (ComposableArrows.mk₂ f g)) =
      ComposableArrows.mk₂ ((MfldOp.Fam.componentsFunctor n).map f)
        ((MfldOp.Fam.componentsFunctor n).map g) :=
  (components_app_ofNerve_app (ComposableArrows.mk₂ f g)).trans
    (nerveMap_app_mk₂ (MfldOp.Fam.componentsFunctor n) f g)

end MfldOp

section SymmetricMonoidal

variable {n : ℕ}

/-- Let `j : K ⟶ MfldOp n` be a map through which the morphisms from a family to the families
of disjoint unions of its members lift, as do the `2`-simplices of `MfldOp n` whose two edges
out of the first vertex lift.  Then the map of connected components sends every edge of `K`
that is coCartesian over the nerve of pointed finite sets to a coCartesian edge of the finite
families of types. -/
theorem isCoCartesianEdge_components_app {K : SSet.{1}} (j : K ⟶ MfldOp.{0} n)
    (hj₁ : ∀ (k : K _⦋0⦌) (X : MfldOp.Fam.{0} n) {l : ℕ} (α : Fin X.1 → Option (Fin l)),
      j.app _ k = (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌) (nerveEquiv.symm X) →
      ∃ g : K _⦋1⦌, K.δ 1 g = k ∧ j.app _ g =
        (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (MfldOp.Fam.pushHom X α)))
    (hj₂ : ∀ (s : (MfldOp.{0} n) _⦋2⦌) (a b : K _⦋1⦌), (MfldOp.{0} n).δ 2 s = j.app _ a →
      (MfldOp.{0} n).δ 1 s = j.app _ b →
      ∃ t : K _⦋2⦌, K.δ 2 t = a ∧ K.δ 1 t = b ∧ j.app _ t = s)
    (e : K _⦋1⦌) (he : IsCoCartesianEdge (j ≫ MfldOp.proj n) e) :
    IsCoCartesianEdge TypeFam.proj ((j ≫ MfldOp.components n).app _ e) := by
  obtain ⟨X, Y, φ, hφ⟩ : ∃ (X Y : MfldOp.Fam.{0} n) (φ : X ⟶ Y), j.app _ e =
      (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ (j.app _ e)⟩
  let α : FinPtd.of.{1} X.1 ⟶ FinPtd.of Y.1 := MfldOp.Fam.Hom.index φ
  obtain ⟨ψ, ⟨hψ₁, hψ₂⟩, -⟩ := MfldOp.Fam.existsUnique_pushHom_comp_eq X α (β := some) φ
    (fun i => (Option.bind_fun_some _).symm)
  -- the morphism to the family of disjoint unions, as an edge of `K` out of the source of `e`
  have hsrc : j.app _ (K.δ 1 e) =
      (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌) (nerveEquiv.symm X) := by
    rw [SSet.δ_naturality_apply, hφ]
    exact MfldOp.δ_one_ofNerve_app_mk₁ φ
  obtain ⟨g, hg1, hg2⟩ := hj₁ (K.δ 1 e) X α hsrc
  have hpe : (j ≫ MfldOp.proj n).app _ e = ComposableArrows.mk₁ α := by
    change (MfldOp.proj n).app _ (j.app _ e) = _
    rw [hφ]
    exact MfldOp.proj_app_edge φ
  have hpg : (j ≫ MfldOp.proj n).app _ g = ComposableArrows.mk₁ α := by
    change (MfldOp.proj n).app _ (j.app _ g) = _
    rw [hg2]
    exact MfldOp.proj_app_edge _
  -- the factorisation of that morphism through `e`
  obtain ⟨σ, hσ2, hσ1, hστ⟩ := he.exists_two_simplex g hg1
    (ComposableArrows.mk₂ α (𝟙 _)) ((nerve.δ₂_mk₂_eq _ _).trans hpe.symm)
    ((nerve.δ₁_mk₂_eq _ _).trans
      ((congrArg ComposableArrows.mk₁ (Category.comp_id _)).trans hpg.symm))
  -- the two other faces of the `3`-simplex that compares the factorisations
  obtain ⟨σ₁, hσ₁2, hσ₁1, hσ₁⟩ := hj₂ ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋2⦌)
      (ComposableArrows.mk₂ (MfldOp.Fam.pushHom X α) ψ)) g e
    ((MfldOp.δ_two_ofNerve_app_mk₂ _ _).trans hg2.symm)
    ((MfldOp.δ_one_ofNerve_app_mk₂ _ _).trans ((congrArg _ (congrArg _ hψ₂)).trans hφ.symm))
  obtain ⟨σ₂, hσ₂2, hσ₂1, hσ₂⟩ := hj₂ ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋2⦌)
      (ComposableArrows.mk₂ φ (𝟙 Y))) e e
    ((MfldOp.δ_two_ofNerve_app_mk₂ _ _).trans hφ.symm)
    ((MfldOp.δ_one_ofNerve_app_mk₂ _ _).trans
      ((congrArg _ (congrArg _ (Category.comp_id φ))).trans hφ.symm))
  obtain ⟨ρ, hρ1, hρ2, hρ3, hρτ⟩ := he.exists_three_simplex σ₁ σ₂ σ hσ2 (hσ₂2.trans hσ2.symm)
    (hσ₁2.trans hσ1.symm) (hσ₁1.trans hσ₂1.symm) (ComposableArrows.mk₃ α (𝟙 _) (𝟙 _))
    (by
      change _ = (MfldOp.proj n).app _ (j.app _ σ₁)
      rw [hσ₁, MfldOp.proj_app_ofNerve_app_mk₂, hψ₁]
      exact (nerve_δ₁_mk₃ _ _ _).trans
        (congrArg (fun f => ComposableArrows.mk₂ f (𝟙 (FinPtd.of.{1} Y.1))) (Category.comp_id α)))
    (by
      change _ = (MfldOp.proj n).app _ (j.app _ σ₂)
      rw [hσ₂, MfldOp.proj_app_ofNerve_app_mk₂]
      exact (nerve_δ₂_mk₃ _ _ _).trans
        (congrArg (ComposableArrows.mk₂ α) (Category.comp_id (𝟙 (FinPtd.of.{1} Y.1)))))
    ((nerve_δ₃_mk₃ _ _ _).trans hστ.symm)
  -- the image of the `3`-simplex is a chain of three morphisms of families of types
  obtain ⟨x₀, x₁, x₂, x₃, a, b, c, hρ⟩ :=
    ComposableArrows.mk₃_surjective ((j ≫ MfldOp.components n).app _ ρ)
  have E1 : ComposableArrows.mk₂
      ((MfldOp.Fam.componentsFunctor n).map (MfldOp.Fam.pushHom X α))
      ((MfldOp.Fam.componentsFunctor n).map ψ) = ComposableArrows.mk₂ (a ≫ b) c := by
    have h := SSet.δ_naturality_apply (j ≫ MfldOp.components n) (1 : Fin 4) ρ
    rw [hρ1, hρ] at h
    have h' : (j ≫ MfldOp.components n).app _ σ₁ = _ :=
      (congrArg ((MfldOp.components n).app _) hσ₁).trans
        (MfldOp.components_app_ofNerve_app_mk₂ _ _)
    exact h'.symm.trans (h.trans (nerve_δ₁_mk₃ _ _ _))
  have E2 : ComposableArrows.mk₂ ((MfldOp.Fam.componentsFunctor n).map φ)
      ((MfldOp.Fam.componentsFunctor n).map (𝟙 Y)) = ComposableArrows.mk₂ a (b ≫ c) := by
    have h := SSet.δ_naturality_apply (j ≫ MfldOp.components n) (2 : Fin 4) ρ
    rw [hρ2, hρ] at h
    have h' : (j ≫ MfldOp.components n).app _ σ₂ = _ :=
      (congrArg ((MfldOp.components n).app _) hσ₂).trans
        (MfldOp.components_app_ofNerve_app_mk₂ _ _)
    exact h'.symm.trans (h.trans (nerve_δ₂_mk₃ _ _ _))
  have E3 : ComposableArrows.mk₁ (TypeFam.index.map b) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} Y.1)) := by
    have h : TypeFam.proj.app _ ((j ≫ MfldOp.components n).app _ ρ) =
        ComposableArrows.mk₃ α (𝟙 _) (𝟙 _) := hρτ
    rw [hρ] at h
    have hb1 : TypeFam.proj.app (op ⦋1⦌) (ComposableArrows.mk₁ b) =
        ComposableArrows.mk₁ (TypeFam.index.map b) := nerveMap_app_mk₁ _ _
    have hb2 : (nerve TypeFam).δ 0 ((nerve TypeFam).δ 3 (ComposableArrows.mk₃ a b c)) =
        ComposableArrows.mk₁ b :=
      (congrArg _ (nerve_δ₃_mk₃ a b c)).trans (nerve.δ₀_mk₂_eq a b)
    have hb3 := (SSet.δ_naturality_apply TypeFam.proj (0 : Fin 3)
      ((nerve TypeFam).δ 3 (ComposableArrows.mk₃ a b c))).trans
        (congrArg _ (SSet.δ_naturality_apply TypeFam.proj (3 : Fin 4)
          (ComposableArrows.mk₃ a b c)))
    have hb4 : NFin.{1}.δ 0 (NFin.{1}.δ 3 (ComposableArrows.mk₃ α (𝟙 _) (𝟙 _))) =
        ComposableArrows.mk₁ (𝟙 (FinPtd.of.{1} Y.1)) :=
      (congrArg _ (nerve_δ₃_mk₃ _ _ _)).trans (nerve.δ₀_mk₂_eq _ _)
    exact hb1.symm.trans ((congrArg _ hb2.symm).trans
      (hb3.trans ((congrArg _ (congrArg _ h)).trans hb4)))
  have e2 : ComposableArrows.mk₁ ((MfldOp.Fam.componentsFunctor n).map φ) =
      ComposableArrows.mk₁ a :=
    (nerve.δ₂_mk₂_eq _ _).symm.trans
      ((congrArg ((nerve TypeFam).δ 2) E2).trans (nerve.δ₂_mk₂_eq _ _))
  obtain ⟨h₀, h₁, ha⟩ := (mk₁_eq_mk₁_iff _ _).1 e2
  subst h₀ h₁
  have e2' : ComposableArrows.mk₁ ((MfldOp.Fam.componentsFunctor n).map (𝟙 Y)) =
      ComposableArrows.mk₁ (b ≫ c) :=
    (nerve.δ₀_mk₂_eq _ _).symm.trans
      ((congrArg ((nerve TypeFam).δ 0) E2).trans (nerve.δ₀_mk₂_eq _ _))
  obtain ⟨_, h₃, hbc⟩ := (mk₁_eq_mk₁_iff _ _).1 e2'
  subst h₃
  have e1 : ComposableArrows.mk₁ ((MfldOp.Fam.componentsFunctor n).map ψ) =
      ComposableArrows.mk₁ c :=
    (nerve.δ₀_mk₂_eq _ _).symm.trans
      ((congrArg ((nerve TypeFam).δ 0) E1).trans (nerve.δ₀_mk₂_eq _ _))
  obtain ⟨h₂, _, hc⟩ := (mk₁_eq_mk₁_iff _ _).1 e1
  subst h₂
  have e1' : ComposableArrows.mk₁
      ((MfldOp.Fam.componentsFunctor n).map (MfldOp.Fam.pushHom X α)) =
      ComposableArrows.mk₁ (a ≫ b) :=
    (nerve.δ₂_mk₂_eq _ _).symm.trans
      ((congrArg ((nerve TypeFam).δ 2) E1).trans (nerve.δ₂_mk₂_eq _ _))
  obtain ⟨_, _, hab⟩ := (mk₁_eq_mk₁_iff _ _).1 e1'
  obtain ⟨_, _, hidx⟩ := (mk₁_eq_mk₁_iff _ _).1 E3
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at ha hbc hc hab hidx
  subst ha hc
  have hidx' : TypeFam.index.map b = 𝟙 (FinPtd.of.{1} Y.1) :=
    hidx.trans ((eqToHom_trans _ _).trans (eqToHom_refl _ _))
  -- the comparison morphism is an isomorphism, and `e` is the coCartesian morphism up to it
  have hq : (MfldOp.Fam.componentsFunctor n).map ψ ≫ b = 𝟙 _ := by
    obtain ⟨h, -, huniq⟩ := TypeFam.existsUnique_of_bijective
      ((MfldOp.Fam.componentsFunctor n).map (MfldOp.Fam.pushHom X α))
      (MfldOp.Fam.existsUnique_componentsMap_pushHom X α)
      ((MfldOp.Fam.componentsFunctor n).map (MfldOp.Fam.pushHom X α)) (𝟙 _) (Category.comp_id _)
    refine (huniq _ ⟨?_, ?_⟩).trans (huniq _ ⟨TypeFam.index.map_id _, Category.comp_id _⟩).symm
    · exact ((TypeFam.index.map_comp _ _).trans
        ((congrArg (CategoryStruct.comp _) hidx').trans (Category.comp_id _))).trans hψ₁
    · rw [← Category.assoc, ← Functor.map_comp, hψ₂]
      exact hab.symm
  have hw : (j ≫ MfldOp.components n).app _ e = ComposableArrows.mk₁
      ((MfldOp.Fam.componentsFunctor n).map (MfldOp.Fam.pushHom X α) ≫
        (MfldOp.Fam.componentsFunctor n).map ψ) := by
    change (MfldOp.components n).app _ (j.app _ e) = _
    rw [hφ, MfldOp.components_app_edge, ← Functor.map_comp, hψ₂]
  rw [hw]
  exact TypeFam.isCoCartesianEdge_of_bijective _ (TypeFam.existsUnique_comp_of_inverse _ _ b
    (MfldOp.Fam.existsUnique_componentsMap_pushHom X α) hq
    (hbc.symm.trans ((MfldOp.Fam.componentsFunctor n).map_id Y)))

/-- The map of connected components is a symmetric monoidal functor from finitary manifolds
with disjoint union to sets with disjoint union: the set of components of a disjoint union is
the disjoint union of the sets of components. -/
theorem isSymMonFunctor_components (n : ℕ) :
    IsSymMonFunctor (MfldOp.proj n) TypeFam.proj (MfldOp.components n) :=
  ⟨MfldOp.components_comp_proj n, fun e he =>
    isCoCartesianEdge_components_app (𝟙 _)
      (fun _ X _ α hk =>
        ⟨_, (MfldOp.δ_one_ofNerve_app_mk₁ (MfldOp.Fam.pushHom X α)).trans hk.symm, rfl⟩)
      (fun s _ _ ha hb => ⟨s, ha, hb, rfl⟩) e he⟩

/-- A `2`-simplex of `MfldOp n` lies in `DiskOp n` as soon as its two edges out of the first
vertex do: its vertices are vertices of these edges. -/
theorem mem_diskOp_of_δ_mem (s : (MfldOp.{u} n) _⦋2⦌)
    (h₂ : (MfldOp.{u} n).δ 2 s ∈ (DiskOp.{u} n).obj _)
    (h₁ : (MfldOp.{u} n).δ 1 s ∈ (DiskOp.{u} n).obj _) : s ∈ (DiskOp.{u} n).obj (op ⦋2⦌) := by
  refine (mem_diskOp_iff_forall_vertex _).2 fun v => ?_
  have hv := SimplexCategory.eq_const_of_zero v
  generalize v.toOrderHom 0 = i at hv
  subst hv
  have key : ∀ (w : ⦋0⦌ ⟶ ⦋1⦌) (k : Fin 3),
      (MfldOp.{u} n).map (w ≫ SimplexCategory.δ k).op s =
        (MfldOp.{u} n).map w.op ((MfldOp.{u} n).δ k s) := fun w k => by
    rw [op_comp, Functor.map_comp]
    rfl
  fin_cases i
  · have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ SimplexCategory.δ (2 : Fin 3) := by
      ext i
      fin_cases i
      rfl
    exact h ▸ key _ 2 ▸ (DiskOp.{u} n).map _ h₂
  · have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (2 : Fin 3) := by
      ext i
      fin_cases i
      rfl
    exact h ▸ key _ 2 ▸ (DiskOp.{u} n).map _ h₂
  · have h : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ SimplexCategory.δ (1 : Fin 3) := by
      ext i
      fin_cases i
      rfl
    exact h ▸ key _ 1 ▸ (DiskOp.{u} n).map _ h₁

/-- The restriction to disks of the map of connected components is a symmetric monoidal
functor from disks to sets with disjoint union. -/
theorem isSymMonFunctor_ι_comp_components (n : ℕ) :
    IsSymMonFunctor ((DiskOp.{0} n).ι ≫ MfldOp.proj n) TypeFam.proj
      ((DiskOp.{0} n).ι ≫ MfldOp.components n) := by
  refine ⟨by rw [Category.assoc, MfldOp.components_comp_proj], fun e he => ?_⟩
  refine isCoCartesianEdge_components_app (DiskOp.{0} n).ι (fun k X l α hk => ?_)
    (fun s a b ha hb => ?_) e he
  · have hsrc := MfldOp.δ_one_ofNerve_app_mk₁ (MfldOp.Fam.pushHom X α)
    have hk' : k.1 = (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌)
        (nerveEquiv.symm X) := hk
    have hmem : ((CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (MfldOp.Fam.pushHom X α)) :
          (MfldOp.{0} n) _⦋1⦌) ∈ (DiskOp.{0} n).obj (op ⦋1⦌) := by
      refine (mem_diskOp_iff_forall_vertex _).2 fun v => ?_
      obtain rfl | rfl : v = SimplexCategory.δ 1 ∨ v = SimplexCategory.δ 0 := by
        have h := SimplexCategory.eq_const_of_zero v
        have h1 := SimplexCategory.eq_const_of_zero (SimplexCategory.δ (1 : Fin 2))
        have h0 := SimplexCategory.eq_const_of_zero (SimplexCategory.δ (0 : Fin 2))
        generalize v.toOrderHom 0 = i at h
        subst h
        rw [h1, h0]
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · have h1 : (MfldOp.{0} n).map (SimplexCategory.δ 1).op _ = _ := hsrc
        rw [h1, ← hk']
        exact k.2
      · have h0 : (MfldOp.{0} n).map (SimplexCategory.δ 0).op _ = _ :=
          MfldOp.δ_zero_ofNerve_app_mk₁ (MfldOp.Fam.pushHom X α)
        rw [h0]
        exact mem_diskOp_of_family_eq_push
          (S := (CoherentNerve.ofNerve (MfldOp.Fam.{0} n)).app (op ⦋0⦌) (nerveEquiv.symm X))
          α rfl (hk' ▸ k.2)
    exact ⟨⟨_, hmem⟩, Subtype.ext (hsrc.trans hk'.symm), rfl⟩
  · exact ⟨⟨s, mem_diskOp_of_δ_mem s (ha ▸ a.2) (hb ▸ b.2)⟩, Subtype.ext ha, Subtype.ext hb, rfl⟩

end SymmetricMonoidal

end FactorizationHomology
