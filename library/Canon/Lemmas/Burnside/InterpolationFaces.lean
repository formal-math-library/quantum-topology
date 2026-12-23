/-
The two faces of a diagram on the cube `2^(n+1)` in the direction of the last coordinate.
-/
import Canon.Lemmas.Burnside.CubeDevissage
import Canon.Lemmas.Burnside.CubeFace
import Canon.Lemmas.Burnside.CubeInterpolation
import Canon.Lemmas.Topology.CollapseStable

/-!
# The faces of the last coordinate of a cube

Let `G` be a homotopy coherent diagram of pointed spaces on the cube category `2^n`, and let
`Z` be a diagram on the cube `2^(n+1)` with the spaces of the pullback of `G` along the functor
that forgets the last coordinate. The vertices of `2^(n+1)` whose last coordinate is `0` form
the bottom face, a set that no morphism leaves, and the other vertices form the top face. If
`Z` has the maps of the pullback of `G` on the bottom face, the part of the realisation of `Z`
over the bottom face is the realisation of `G`. If moreover the realisation of `Z` is
contractible, the part over the top face is the suspension of the realisation of `G`, up to
stable homotopy equivalence: the bottom part, the realisation and the top part form a cofibre
sequence.

## Main definitions

* `HomotopyCoherentDiagram.castHomeomorph`: the homeomorphism between the spaces of a family
  at two equal objects.

## Main results

* `Burnside.bijective_source_target_map_eqToHom`,
  `Burnside.Cube.bijective_source_target_pullback_dropLast`: the pullback of a diagram in the
  Burnside category along the functor that forgets the last coordinate has bijective source and
  target maps on the morphisms in the direction of the last coordinate.
* `Burnside.CubePlus.exists_homeomorph_restrictHocolim_of_map_eq`: the part of the realisation
  over a convex set depends only on the maps between the vertices of the set.
* `Burnside.Cube.isForwardClosedIn_last_eq_false`: no morphism leaves the bottom face.
* `Burnside.Cube.exists_homeomorph_restrictHocolim_pullback_dropLast`: the bottom part of the
  pullback of a diagram is its realisation.
* `Burnside.Cube.stablyEquivalent_restrictHocolim_last_eq_true`: the top part of a contractible
  diagram is the suspension of the bottom part.
-/

universe u w

open CategoryTheory HomotopyCoherentDiagram BoxMap Topology unitInterval

namespace HomotopyCoherentDiagram

variable {C : Type*} [Category C] (X : C → Type w) [∀ c, TopologicalSpace (X c)]

omit [Category C] in
/-- The homeomorphism between the spaces of a family at two equal objects. -/
def castHomeomorph {x x' : C} (h : x = x') : X x ≃ₜ X x' where
  toFun := cast (congrArg X h)
  invFun := cast (congrArg X h.symm)
  left_inv a := by
    subst h
    rfl
  right_inv a := by
    subst h
    rfl
  continuous_toFun := continuous_cast_obj h
  continuous_invFun := continuous_cast_obj h.symm

end HomotopyCoherentDiagram

namespace Burnside

/-- A strictly unitary lax 2-functor to the Burnside category sends a morphism that is an
identity, up to an equality of its source and target, to a correspondence whose source and
target maps are bijective. -/
theorem bijective_source_target_map_eqToHom {C : Type*} [Category C]
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete C) FiniteSet.{u}) {x y : C} (h : x = y) :
    Function.Bijective (F.map (eqToHom h).toLoc).source ∧
      Function.Bijective (F.map (eqToHom h).toLoc).target := by
  subst h
  have h₁ : F.map (eqToHom (rfl : x = x)).toLoc = Correspondence.id (F.obj ⟨x⟩) := F.map_id ⟨x⟩
  rw [h₁]
  exact ⟨Function.bijective_id, Function.bijective_id⟩

namespace CubePlus

variable {n : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}

/-- Two diagrams on the cube with the same maps on the sequences of composable morphisms
between the vertices of a convex set have homeomorphic parts of their realisations over the
set. -/
theorem exists_homeomorph_restrictHocolim_of_map_eq (G G' : HomotopyCoherentDiagram X base)
    (S : Set (Cube n)) (hS : IsConvex S)
    (h : ∀ ⦃x y : Cube n⦄ (p : Quiver.Path x y), x ∈ S → y ∈ S →
      ∀ (t : Fin (p.length - 1) → unitInterval) (a : X x), G.map p (t, a) = G'.map p (t, a)) :
    ∃ e : (restrictHocolim G S hS).right ≃ₜ (restrictHocolim G' S hS).right,
      e (restrictHocolim G S hS).pt = (restrictHocolim G' S hS).pt := by
  refine ⟨hocolimHomeomorph (G.restrict S hS) (G'.restrict S hS) (fun _ => Homeomorph.refl _)
    (fun _ => rfl) fun {x y} p t a => Subtype.ext ?_, rfl⟩
  change (restrictMap G' S p (t, a)).1 = (restrictMap G S p (t, a)).1
  by_cases hxy : x ∈ S ∧ y ∈ S
  · rw [restrictMap_of_mem G' p hxy.1 hxy.2, restrictMap_of_mem G p hxy.1 hxy.2]
    exact (h p hxy.1 hxy.2 t a.1).symm
  · rw [restrictMap_of_not G' p hxy, restrictMap_of_not G p hxy]

end CubePlus

namespace Cube

variable {n : ℕ}

/-- The pullback of a diagram on the cube `2^n` in the Burnside category along the functor that
forgets the last coordinate has, on a morphism between two vertices that differ at most in the
last coordinate, a correspondence whose source and target maps are bijective. -/
theorem bijective_source_target_pullback_dropLast
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}) {x y : Cube (n + 1)}
    (f : x ⟶ y) (h : (dropLast n).obj x = (dropLast n).obj y) :
    Function.Bijective ((pullback (dropLast n) F).map f.toLoc).source ∧
      Function.Bijective ((pullback (dropLast n) F).map f.toLoc).target := by
  have hf : (dropLast n).map f = eqToHom h := Subsingleton.elim _ _
  change Function.Bijective (F.map ((dropLast n).map f).toLoc).source ∧
    Function.Bijective (F.map ((dropLast n).map f).toLoc).target
  rw [hf]
  exact bijective_source_target_map_eqToHom F h

/-- The vertices of the cube `2^(n+1)` whose last coordinate is `0` form a set that no morphism
leaves. -/
theorem isForwardClosedIn_last_eq_false (n : ℕ) :
    IsForwardClosedIn {w : Cube (n + 1) | w.vertex (Fin.last n) = false} Set.univ := by
  refine ⟨Set.subset_univ _, fun x y hxy hx _ => ?_⟩
  obtain ⟨f⟩ := hxy
  by_contra hy
  have h := last_eq_true_of_hom f (by simpa using hy)
  exact Bool.false_ne_true ((show x.vertex (Fin.last n) = false from hx).symm.trans h)

variable {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {base : ∀ v, X v}

/-- **The bottom face of a pulled back diagram.** Let `G` be a homotopy coherent diagram on the
cube `2^n`. The part of the realisation of the pullback of `G` to the cube `2^(n+1)`, along the
functor that forgets the last coordinate, over the vertices whose last coordinate is `0` is
homeomorphic to the realisation of `G`, as a pointed space. -/
theorem exists_homeomorph_restrictHocolim_pullback_dropLast (G : HomotopyCoherentDiagram X base)
    (hT : IsConvex {w : Cube (n + 1) | w.vertex (Fin.last n) = false}) :
    ∃ e : (Hocolim (CubePlus.extend G)).right ≃ₜ
        (CubePlus.restrictHocolim (G.pullback (dropLast n))
          {w : Cube (n + 1) | w.vertex (Fin.last n) = false} hT).right,
      e (Hocolim (CubePlus.extend G)).pt =
        (CubePlus.restrictHocolim (G.pullback (dropLast n))
          {w : Cube (n + 1) | w.vertex (Fin.last n) = false} hT).pt := by
  have hlast : Fin.last n ∉ Set.range (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) := by
    rintro ⟨j, hj⟩
    exact (Fin.castSucc_lt_last j).ne hj
  have hmem : ∀ v : Cube n, (face Fin.castSuccEmb (fun _ => false)).obj v ∈
      {w : Cube (n + 1) | w.vertex (Fin.last n) = false} := fun v =>
    face_obj_apply_of_notMem Fin.castSuccEmb (fun _ => false) v hlast
  have hobj : ∀ v : Cube n,
      (face Fin.castSuccEmb (fun _ => false) ⋙ dropLast n).obj v = (𝟭 (Cube n)).obj v :=
    fun v => proj_obj_face_obj Fin.castSuccEmb (fun _ => false) v
  let h : ∀ v : Cube n, X v ≃ₜ RestrictSpace (fun c : Cube (n + 1) => X ((dropLast n).obj c))
      (fun c => base ((dropLast n).obj c)) {w : Cube (n + 1) | w.vertex (Fin.last n) = false}
      ((face Fin.castSuccEmb (fun _ => false)).obj v) := fun v =>
    (castHomeomorph X (hobj v).symm).trans
      (RestrictSpace.homeomorphOfMem (X := fun c : Cube (n + 1) => X ((dropLast n).obj c))
        (base := fun c => base ((dropLast n).obj c)) (hmem v)).symm
  have hval : ∀ (v : Cube n) (a : X v), (h v a).1 = cast (congrArg X (hobj v).symm) a :=
    fun _ _ => rfl
  refine CubePlus.exists_homeomorph_hocolim_extend_of_face Fin.castSuccEmb (fun _ => false) G
    ((G.pullback (dropLast n)).restrict _ hT) (fun _ _ => rfl) h
    (fun v => Subtype.ext ((hval v (base v)).trans (cast_base (X := X) (hobj v).symm)))
    (fun {v v'} p t a => Subtype.ext ?_) (fun u hu => ?_)
  · have key := map_mapPath_of_obj_eq G (face Fin.castSuccEmb (fun _ => false) ⋙ dropLast n)
      (𝟭 (Cube n)) hobj p t a
    have e₁ : (face Fin.castSuccEmb (fun _ => false) ⋙ dropLast n).toPrefunctor.mapPath p =
        (dropLast n).toPrefunctor.mapPath (mapPath (face Fin.castSuccEmb (fun _ => false)) p) :=
      (Prefunctor.mapPath_comp_apply (face Fin.castSuccEmb (fun _ => false)).toPrefunctor
        (dropLast n).toPrefunctor p).trans (congrArg (dropLast n).toPrefunctor.mapPath
          (mapPath_eq_toPrefunctor_mapPath (face Fin.castSuccEmb (fun _ => false)) p).symm)
    have e₂ : (𝟭 (Cube n)).toPrefunctor.mapPath p = p := Prefunctor.mapPath_id p
    rw [e₁, e₂] at key
    exact (restrictMap_of_mem (G.pullback (dropLast n)) _ (hmem v) (hmem v') _ _).trans key
  · obtain ⟨i, hi, hui⟩ := hu
    have hu' : u ∉ {w : Cube (n + 1) | w.vertex (Fin.last n) = false} := by
      refine Fin.lastCases (motive := fun i => i ∉ Set.range (Fin.castSuccEmb : Fin n ↪ _) →
        u.vertex i ≠ false → u ∉ {w : Cube (n + 1) | w.vertex (Fin.last n) = false})
        (fun _ h => h) (fun j hj _ => (hj ⟨j, rfl⟩).elim) i hi hui
    exact ⟨fun a b => (RestrictSpace.eq_pt_of_notMem hu' a).trans
      (RestrictSpace.eq_pt_of_notMem hu' b).symm⟩

/-- **The top face of a contractible diagram on the cube `2^(n+1)`.** Let `Z` be a homotopy
coherent diagram on the cube `2^(n+1)` with the spaces of the pullback of a diagram `G` on the
cube `2^n` along the functor that forgets the last coordinate, and with the maps of this
pullback on the sequences of composable morphisms between vertices whose last coordinate is
`0`. If the parts of the realisation of `Z` form cofibre sequences and the realisation of `Z`
is contracted to its base point by a homotopy fixing the base point, then the part of the
realisation of `Z` over the vertices whose last coordinate is `1` is stably homotopy equivalent
to the suspension of the realisation of `G`. -/
theorem stablyEquivalent_restrictHocolim_last_eq_true
    (Z : HomotopyCoherentDiagram (fun w : Cube (n + 1) => X ((dropLast n).obj w))
      (fun w => base ((dropLast n).obj w)))
    (G : HomotopyCoherentDiagram X base) (hcof : CubePlus.HasCofibreSequences Z)
    (K : C(I × (Hocolim (CubePlus.extend Z)).right, (Hocolim (CubePlus.extend Z)).right))
    (hK0 : ∀ z, K (0, z) = z) (hK1 : ∀ z, K (1, z) = (Hocolim (CubePlus.extend Z)).pt)
    (hKb : ∀ u, K (u, (Hocolim (CubePlus.extend Z)).pt) = (Hocolim (CubePlus.extend Z)).pt)
    (hbot : ∀ ⦃x y : Cube (n + 1)⦄ (P : Quiver.Path x y), x.vertex (Fin.last n) = false →
      y.vertex (Fin.last n) = false → ∀ (t : Fin (P.length - 1) → unitInterval)
        (a : X ((dropLast n).obj x)), Z.map P (t, a) = (G.pullback (dropLast n)).map P (t, a))
    (hU : IsConvex {w : Cube (n + 1) | w.vertex (Fin.last n) = true}) (d : ℤ) :
    FormalSuspension.StablyEquivalent
      ⟨CubePlus.restrictHocolim Z {w : Cube (n + 1) | w.vertex (Fin.last n) = true} hU, d⟩
      ⟨Hocolim (CubePlus.extend G), d + 1⟩ := by
  have hfc := isForwardClosedIn_last_eq_false n
  have hT := hfc.isConvex isConvex_univ
  have hUeq : {w : Cube (n + 1) | w.vertex (Fin.last n) = true} =
      Set.univ \ {w : Cube (n + 1) | w.vertex (Fin.last n) = false} := by
    ext w
    simp
  have hSU : IsRestrictable Set.univ {w : Cube (n + 1) | w.vertex (Fin.last n) = true} := by
    rw [hUeq]
    exact hfc.isRestrictable_diff
  obtain ⟨hi, hA, hc⟩ := hcof _ Set.univ _ hT isConvex_univ hU hfc.isRestrictable hSU
    (Set.subset_univ _) hUeq
  -- the part of the realisation over all vertices is contractible
  let e := CubePlus.restrictHocolimUnivHomeomorph Z
  have hept : e.symm (Hocolim (CubePlus.extend Z)).pt =
      (CubePlus.restrictHocolim Z Set.univ isConvex_univ).pt :=
    e.symm_apply_eq.2 (CubePlus.restrictHocolimUnivHomeomorph_pt Z).symm
  have h₁ := FormalSuspension.stablyEquivalent_collapse_suspend_of_contraction
    (P := CubePlus.restrictHocolim Z _ hT) (Q := CubePlus.restrictHocolim Z _ isConvex_univ)
    (R := CubePlus.restrictHocolim Z _ hU) (CubePlus.restrictHocolimMap Z hT isConvex_univ _) hi
    rfl hA (CubePlus.restrictHocolimMap Z isConvex_univ hU hSU) hc rfl
    (⟨fun z => e.symm (K (z.1, e z.2)), by fun_prop⟩ :
      C(I × (CubePlus.restrictHocolim Z Set.univ isConvex_univ).right,
        (CubePlus.restrictHocolim Z Set.univ isConvex_univ).right))
    (fun z => by
      change e.symm (K (0, e z)) = z
      rw [hK0, e.symm_apply_apply])
    (fun z => by
      change e.symm (K (1, e z)) = _
      rw [hK1, hept])
    (fun u => by
      change e.symm (K (u, e (CubePlus.restrictHocolim Z Set.univ isConvex_univ).pt)) = _
      rw [CubePlus.restrictHocolimUnivHomeomorph_pt, hKb, hept]) d
  -- the part over the bottom face is the realisation of `G`
  obtain ⟨e₁, he₁⟩ := CubePlus.exists_homeomorph_restrictHocolim_of_map_eq Z
    (G.pullback (dropLast n)) _ hT fun x y P hx hy => hbot P hx hy
  obtain ⟨e₂, he₂⟩ := exists_homeomorph_restrictHocolim_pullback_dropLast G hT
  exact h₁.trans (FormalSuspension.stablyEquivalent_of_basedHomotopyEquiv rfl
    (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph (e₁.trans e₂.symm)
      ((congrArg e₂.symm he₁).trans (e₂.symm_apply_eq.2 he₂.symm))))

end Cube

end Burnside
