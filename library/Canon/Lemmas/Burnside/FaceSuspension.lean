/-
The realisation of a diagram concentrated on a face of the cube is a suspension of the
realisation of the face.
-/
import Canon.Lemmas.BoxMap.WedgeCofibred
import Canon.Lemmas.Burnside.CubeRestrictHomeomorph
import Canon.Lemmas.Burnside.InterpolationFaces
import Canon.Lemmas.Burnside.PullbackContractible

/-!
# Diagrams concentrated on a face of the cube

Let `f` be an injection of the coordinates of the cube `2^n` into those of the cube `2^n'`, and
let `σ` fix the other coordinates, `j` of them to `1`. A homotopy coherent diagram on `2^n'`
whose spaces outside the face of `f` and `σ` have one point has, stably, the realisation of the
`j`-fold suspension of its restriction to the face. Consequently, for a spatial refinement of a
diagram in the Burnside category on `2^n'` whose sets outside the face are empty, the
realisation is stably homotopy equivalent to the `j`-fold formal suspension of the realisation
of the pullback along the face functor.

The proof is an induction on `j`. If the coordinate `c` is fixed to `1`, pull the diagram back
along the functor that sets the coordinate `c` to `1`. The realisation of the new diagram is
contractible; its part over the vertices with `c = 1` is the realisation of the given diagram,
and its part over the vertices with `c = 0` is concentrated on the face in which `c` is fixed to
`0` instead. The cofibre sequence of the two parts shows that the first is the suspension of the
second.

## Main results

* `Burnside.CubePlus.stablyEquivalent_hocolim_extend_of_face`: the statement for homotopy
  coherent diagrams.
* `Burnside.SpatialRefinement.realization_stablyEquivalent_suspend_pullback_face`: the
  statement for spatial refinements.
-/

universe w

open CategoryTheory HomotopyCoherentDiagram Topology Topology.FormalSuspension

namespace Burnside

namespace CubePlus

variable {n n' : ℕ} {X : Cube n → Type w} [∀ v, TopologicalSpace (X v)] {bX : ∀ v, X v}
  (f : Fin n ↪ Fin n') (G : HomotopyCoherentDiagram X bX)

open Classical in
/-- The induction for `Burnside.CubePlus.stablyEquivalent_hocolim_extend_of_face`, on the number
of coordinates fixed to `1`. -/
theorem stablyEquivalent_hocolim_extend_of_face_aux (m : ℕ) :
    ∀ {Y : Cube n' → Type w} [∀ v, TopologicalSpace (Y v)] [∀ v, T2Space (Y v)]
      [∀ v, CompactSpace (Y v)] {bY : ∀ v, Y v} (G' : HomotopyCoherentDiagram Y bY)
      (_ : ∀ v, Cofibred ({bY v} : Set (Y v))) (σ : Fin n' → Bool)
      (_ : (Finset.univ.filter fun i => i ∉ Set.range f ∧ σ i = true).card = m)
      (h : ∀ v, X v ≃ₜ Y ((Cube.face f σ).obj v))
      (_ : ∀ v, h v (bX v) = bY ((Cube.face f σ).obj v))
      (_ : ∀ {v v' : Cube n} (p : Quiver.Path v v') (t : ℕ → unitInterval) (a : X v),
        G'.map (mapPath (Cube.face f σ) p) (fun j => t j, h v a) =
          h v' (G.map p (fun j => t j, a)))
      (_ : ∀ u : Cube n', (∃ i, i ∉ Set.range f ∧ u.vertex i ≠ σ i) → Subsingleton (Y u))
      (d : ℤ), StablyEquivalent ⟨Hocolim (extend G'), d⟩ ⟨Hocolim (extend G), d + m⟩ := by
  induction m with
  | zero =>
    intro Y _ _ _ bY G' _ σ hm h hbase hnat htriv d
    have hσ : ∀ i, i ∉ Set.range f → σ i = false := by
      intro i hi
      have h0 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 hm) (Finset.mem_univ i)
      cases hσi : σ i with
      | false => rfl
      | true => exact absurd ⟨hi, hσi⟩ h0
    obtain ⟨e, he⟩ := exists_homeomorph_hocolim_extend_of_face f σ G G' hσ h hbase hnat htriv
    have key := stablyEquivalent_of_basedHomotopyEquiv
      (E := ⟨Hocolim (extend G), d⟩) (F := ⟨Hocolim (extend G'), d⟩) rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e he)
    rw [Nat.cast_zero, add_zero]
    exact key.symm
  | succ m ih =>
    intro Y _ _ _ bY G' hbY σ hm h hbase hnat htriv d
    -- a coordinate fixed to `1`
    obtain ⟨c, hcmem⟩ : (Finset.univ.filter fun i => i ∉ Set.range f ∧ σ i = true).Nonempty :=
      Finset.card_pos.1 (by rw [hm]; exact Nat.succ_pos m)
    obtain ⟨hc, hσc⟩ := (Finset.mem_filter.1 hcmem).2
    have hm' : (Finset.univ.filter fun i => i ∉ Set.range f ∧
        Function.update σ c false i = true).card = m := by
      have e : (Finset.univ.filter fun i => i ∉ Set.range f ∧
          Function.update σ c false i = true) =
          (Finset.univ.filter fun i => i ∉ Set.range f ∧ σ i = true).erase c := by
        ext i
        by_cases hi : i = c
        · subst hi
          simp
        · simp [hi]
      rw [e, Finset.card_erase_of_mem hcmem, hm]
      rfl
    -- the pullback along the functor that sets the coordinate `c` to `1`
    have hT := Cube.isForwardClosedIn_zeroFace c
    obtain ⟨K, hK0, hK1, hKb⟩ := exists_contraction_hocolim_extend_pullback_up G' c
    have : Subsingleton (PointedTopCat.of PUnit.{w + 1} PUnit.unit).right :=
      inferInstanceAs (Subsingleton PUnit)
    have hcontr : StablyEquivalent ⟨Hocolim (extend (G'.pullback (Cube.up c))), 0⟩
        ⟨PointedTopCat.of PUnit.{w + 1} PUnit.unit, 0⟩ :=
      stablyEquivalent_of_contraction ⟨Hocolim (extend (G'.pullback (Cube.up c))), 0⟩ K hK0 hK1
        hKb (PointedTopCat.of PUnit PUnit.unit) 0
    have hstep := stablyEquivalent_restrictHocolim_diff_suspend (G'.pullback (Cube.up c))
      (fun w => hbY ((Cube.up c).obj w)) hT hcontr d
    -- the part over the vertices with `c = 1` is the realisation of the given diagram
    have hup : ∀ w, w ∈ (Set.univ : Set (Cube n')) \ Cube.zeroFace c → (Cube.up c).obj w = w :=
      fun w hw => Cube.up_obj_of_apply_eq_true c ((Cube.mem_univ_diff_zeroFace c w).1 hw)
    obtain ⟨e₁, he₁⟩ := exists_homeomorph_restrictHocolim (G'.pullback (Cube.up c)) G'
      (Set.univ \ Cube.zeroFace c) (hT.isConvex_diff isConvex_univ)
      (fun w hw => castHomeomorph Y (hup w hw)) (fun w hw => cast_base (hup w hw))
      (fun {v v'} p hv hv' t a => map_eq_cast_map_mapPath_of_obj_eq_self G' (Cube.up c)
        (fun g hv => Cube.up_obj_eq_self_of_hom c g hv) p (hup v hv) (hup v' hv') t a)
      (fun u hu => htriv u ⟨c, hc, by
        have huc : u.vertex c = false := by
          by_contra hne
          exact hu ⟨trivial, hne⟩
        rw [huc, hσc]
        exact Bool.false_ne_true⟩)
    -- the part over the vertices with `c = 0` is concentrated on the face with `c` fixed to `0`
    have hface : ∀ v, (Cube.up c).obj ((Cube.face f (Function.update σ c false)).obj v) =
        (Cube.face f σ).obj v := Cube.up_obj_face_obj f σ hc hσc
    have hmem : ∀ v, (Cube.face f (Function.update σ c false)).obj v ∈ Cube.zeroFace c :=
      fun v => (Cube.face_obj_apply_of_notMem f _ v hc).trans (Function.update_self c false σ)
    have h₂ := ih ((G'.pullback (Cube.up c)).restrict (Cube.zeroFace c) (hT.isConvex isConvex_univ))
      (fun w => RestrictSpace.cofibred_pt _ w (hbY ((Cube.up c).obj w)))
      (Function.update σ c false) hm'
      (fun v => (h v).trans ((castHomeomorph Y (hface v).symm).trans
        (RestrictSpace.homeomorphOfMem (X := fun w => Y ((Cube.up c).obj w))
          (base := fun w => bY ((Cube.up c).obj w)) (hmem v)).symm))
      (fun v => Subtype.ext ((congrArg (cast (congrArg Y (hface v).symm)) (hbase v)).trans
        (cast_base (hface v).symm)))
      (fun {v v'} p t a => by
        refine Subtype.ext ?_
        have key := map_mapPath_of_obj_eq G' (Cube.face f (Function.update σ c false) ⋙ Cube.up c)
          (Cube.face f σ) hface p t (h v a)
        have e₁ : (Cube.face f (Function.update σ c false) ⋙ Cube.up c).toPrefunctor.mapPath p =
            (Cube.up c).toPrefunctor.mapPath
              (mapPath (Cube.face f (Function.update σ c false)) p) :=
          (Prefunctor.mapPath_comp_apply (Cube.face f (Function.update σ c false)).toPrefunctor
            (Cube.up c).toPrefunctor p).trans (congrArg (Cube.up c).toPrefunctor.mapPath
              (mapPath_eq_toPrefunctor_mapPath _ p).symm)
        have e₂ : (Cube.face f σ).toPrefunctor.mapPath p = mapPath (Cube.face f σ) p :=
          (mapPath_eq_toPrefunctor_mapPath _ p).symm
        have key' : G'.map ((Cube.up c).toPrefunctor.mapPath
              (mapPath (Cube.face f (Function.update σ c false)) p))
            (fun j => t j, cast (congrArg Y (hface v).symm) (h v a)) =
            cast (congrArg Y (hface v').symm)
              (G'.map (mapPath (Cube.face f σ) p) (fun j => t j, h v a)) :=
          ((congrArg (fun P : Quiver.Path
              ((Cube.up c).obj ((Cube.face f (Function.update σ c false)).obj v))
              ((Cube.up c).obj ((Cube.face f (Function.update σ c false)).obj v')) =>
              G'.map P (fun j => t j, cast (congrArg Y (hface v).symm) (h v a))) e₁).symm.trans
            key).trans (congrArg (fun P : Quiver.Path ((Cube.face f σ).obj v)
              ((Cube.face f σ).obj v') =>
              cast (congrArg Y (hface v').symm) (G'.map P (fun j => t j, h v a))) e₂)
        exact (restrictMap_of_mem (G'.pullback (Cube.up c)) _ (hmem v) (hmem v') _ _).trans
          (key'.trans (congrArg (cast (congrArg Y (hface v').symm)) (hnat p t a))))
      (fun u ⟨i, hi, hne⟩ => by
        by_cases hic : i = c
        · subst hic
          refine RestrictSpace.subsingleton_of_notMem fun hu => hne ?_
          rw [Function.update_self]
          exact hu
        · have := htriv ((Cube.up c).obj u) ⟨i, hi, by
            rw [Cube.up_obj_apply_of_ne c u hic]
            rwa [Function.update_of_ne hic] at hne⟩
          exact ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩)
      (d + 1)
    have h₁ := stablyEquivalent_of_basedHomotopyEquiv
      (E := ⟨restrictHocolim (G'.pullback (Cube.up c)) (Set.univ \ Cube.zeroFace c)
        (hT.isConvex_diff isConvex_univ), d⟩) (F := ⟨Hocolim (extend G'), d⟩) rfl
      (ContinuousMap.nonempty_basedHomotopyEquiv_of_homeomorph e₁ he₁)
    have e : d + ((m + 1 : ℕ) : ℤ) = d + 1 + m := by
      push_cast
      ring
    rw [e]
    exact h₁.symm.trans (hstep.trans h₂)

open Classical in
/-- **A diagram concentrated on a face of the cube.** Let `f` be an injection of the coordinates
of the cube `2^n` into those of the cube `2^n'` and let `σ` fix the other coordinates. Let `G'`
be a homotopy coherent diagram of compact Hausdorff spaces with cofibred base points on `2^n'`
whose spaces at the vertices outside the face have one point, and let `G` be a diagram on `2^n`
with homeomorphisms from its spaces to the spaces of `G'` at the vertices of the face that keep
the base points and commute with the maps of the two diagrams. Then the homotopy colimit of the
extension of `G'` is stably homotopy equivalent to the suspension of the homotopy colimit of the
extension of `G`, once for every coordinate that `σ` fixes to `1`. -/
theorem stablyEquivalent_hocolim_extend_of_face
    {Y : Cube n' → Type w} [∀ v, TopologicalSpace (Y v)] [∀ v, T2Space (Y v)]
    [∀ v, CompactSpace (Y v)] {bY : ∀ v, Y v} (G' : HomotopyCoherentDiagram Y bY)
    (hbY : ∀ v, Cofibred ({bY v} : Set (Y v))) (σ : Fin n' → Bool)
    (h : ∀ v, X v ≃ₜ Y ((Cube.face f σ).obj v))
    (hbase : ∀ v, h v (bX v) = bY ((Cube.face f σ).obj v))
    (hnat : ∀ {v v' : Cube n} (p : Quiver.Path v v') (t : ℕ → unitInterval) (a : X v),
      G'.map (mapPath (Cube.face f σ) p) (fun j => t j, h v a) =
        h v' (G.map p (fun j => t j, a)))
    (htriv : ∀ u : Cube n', (∃ i, i ∉ Set.range f ∧ u.vertex i ≠ σ i) → Subsingleton (Y u))
    (d : ℤ) :
    StablyEquivalent ⟨Hocolim (extend G'), d⟩ ⟨Hocolim (extend G),
      d + ((Finset.univ.filter fun i => i ∉ Set.range f ∧ σ i = true).card : ℤ)⟩ :=
  stablyEquivalent_hocolim_extend_of_face_aux f G _ G' hbY σ rfl h hbase hnat htriv d

end CubePlus

namespace SpatialRefinement

open BoxMap

variable {n n' : ℕ}

open Classical in
/-- **The realisation of a refinement concentrated on a face of the cube.** Let `f` be an
injection of the coordinates of the cube `2^n` into those of the cube `2^n'`, let `σ` fix the
other coordinates, and let `R'` be a spatial refinement of a diagram in the Burnside category on
`2^n'` whose sets at the vertices outside the face are empty. Then the realisation of `R'` is
stably homotopy equivalent to the formal suspension of the realisation of the pullback of `R'`
along the face functor, once for every coordinate that `σ` fixes to `1`. -/
theorem realization_stablyEquivalent_suspend_pullback_face
    (f : Fin n ↪ Fin n') (σ : Fin n' → Bool)
    {F' : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n')) FiniteSet.{w}} {k : ℕ}
    (R' : SpatialRefinement F' k)
    (hF' : ∀ u : Cube n', (∃ i, i ∉ Set.range f ∧ u.vertex i ≠ σ i) →
      IsEmpty (F'.obj ⟨u⟩).carrier) :
    R'.realization.StablyEquivalent ((R'.pullback (Cube.face f σ)).realization.suspend
      ((Finset.univ.filter fun i => i ∉ Set.range f ∧ σ i = true).card : ℤ)) := by
  have := compactSpace_wedge F' k
  exact CubePlus.stablyEquivalent_hocolim_extend_of_face f
    (R'.pullback (Cube.face f σ)).diagram R'.diagram
    (fun _ => Wedge.cofibred_singleton_base) σ (fun _ => Homeomorph.refl _) (fun _ => rfl)
    (fun p t a => (R'.pullback_map (Cube.face f σ) p (fun j => t j) a).symm)
    (fun u hu => by
      have := hF' u hu
      exact Wedge.subsingleton_of_isEmpty _ k)
    (-(k : ℤ))

end SpatialRefinement

end Burnside
