import Canon.Bordism.Higher.LinearAction
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.HigherCat.SingularAction
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.Lemmas.HigherCat.Equivariant
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.Lemmas.HigherCat.ModExamples
import Canon.Lemmas.HigherCat.OrbitPresheaf
import Canon.Lemmas.HigherCat.SingularSign
import Canon.Topology.OrthonormalFrameBundle

/-!
# Tests of weak equivalences of simplicial sets with an action

Equivariant weak equivalences contain the isomorphisms, satisfy two out of three, survive
restriction along a homomorphism, induce weak homotopy equivalences of homotopy fixed points and,
without a group, are the weak homotopy equivalences. Between sets with an action of a discrete group
they are the bijective equivariant maps, so a map that is only bijective on orbits is none. The
projection to any simplicial set with an action from its product with the universal space is one:
free resolutions exist, for instance of the singular complex of an orthonormal frame bundle with its
action of the orthogonal group. The collapse of the universal space to the point is one although no
equivariant map goes back, so neither equivariant homotopy inverses nor bijectivity on fixed points
is asked; the collapse of the nerve of a group is none although it is bijective on components, and
the orthogonal group of the line, acting on itself, is not weakly contractible.
-/

namespace HigherCat.EquivariantWeakEquivalenceSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

open homotopyFixedPoints (universalSpace)

open ModExamples

universe u

variable {G : SSet.{u}} [MonObj G] {P Q R : Mod SSet.{u} G}

/-! ### Properties -/

/-- An isomorphism of simplicial sets with an action is a weak equivalence. -/
theorem of_iso (e : P ≅ Q) : IsEquivariantWeakEquivalence e.hom :=
  HigherCat.isWeakEquivalence_iso ((Mod.forget G).mapIso e)

/-- Equivariant weak equivalences compose. -/
theorem comp {f : P ⟶ Q} {g : Q ⟶ R} (hf : IsEquivariantWeakEquivalence f)
    (hg : IsEquivariantWeakEquivalence g) : IsEquivariantWeakEquivalence (f ≫ g) :=
  IsWeakEquivalence.comp hf hg

/-- Two out of three, the first map and the composite given. -/
theorem of_comp_left {f : P ⟶ Q} {g : Q ⟶ R} (hf : IsEquivariantWeakEquivalence f)
    (hfg : IsEquivariantWeakEquivalence (f ≫ g)) : IsEquivariantWeakEquivalence g :=
  IsWeakEquivalence.of_comp_left hf hfg

/-- Two out of three, the second map and the composite given. -/
theorem of_comp_right {f : P ⟶ Q} {g : Q ⟶ R} (hg : IsEquivariantWeakEquivalence g)
    (hfg : IsEquivariantWeakEquivalence (f ≫ g)) : IsEquivariantWeakEquivalence f :=
  IsWeakEquivalence.of_comp_right hg hfg

/-- Restricting the action along a homomorphism of simplicial monoids keeps and detects weak
equivalences, as restriction from the general linear to the orthogonal group has to. -/
theorem map_comap_iff {H : SSet.{u}} [MonObj H] (φ : H ⟶ G) [IsMonHom φ] (f : P ⟶ Q) :
    IsEquivariantWeakEquivalence ((Mod.comap φ).map f) ↔ IsEquivariantWeakEquivalence f :=
  Iff.rfl

/-- Without a group the notion is weak homotopy equivalence of simplicial sets. -/
theorem trivial_monoid_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsEquivariantWeakEquivalence (Mod.Hom.mk'' f (by simp) :
      (⟨X⟩ : Mod SSet.{u} (𝟙_ SSet.{u})) ⟶ ⟨Y⟩) ↔ IsWeakEquivalence f :=
  Iff.rfl

/-- Homotopy fixed points are invariant: for a simplicial group, an equivariant weak equivalence of
Kan complexes induces a weak homotopy equivalence of their homotopy fixed points. -/
theorem homotopyFixedPoints_map {G : SSet.{u}} [GrpObj G] {P Q : Mod SSet.{u} G}
    [SSet.KanComplex P.X] [SSet.KanComplex Q.X] {f : P ⟶ Q} (hf : IsEquivariantWeakEquivalence f) :
    IsWeakEquivalence (show homotopyFixedPoints G P.X ⟶ homotopyFixedPoints G Q.X from
      CobordismLow.equivariantPostcomp (universalSpace G) f.hom) :=
  CobordismLow.isWeakEquivalence_equivariantPostcomp
    (fun _ p => smulApp_universalSpace_injective G p) f.hom hf

/-! ### Discrete groups acting on sets -/

/-- Between two sets with an action the equivariant weak equivalences are the bijections. -/
theorem discrete_iff_bijective (Γ : Type u) [Group Γ] {S T : Type u} [MulAction Γ S]
    [MulAction Γ T] (f : S → T) (hf : ∀ (γ : Γ) (s : S), f (γ • s) = γ • f s) :
    IsEquivariantWeakEquivalence (discreteHom Γ f hf) ↔ Function.Bijective f :=
  isWeakEquivalence_const_map_iff f

/-- The collapse of a free orbit of a group of two elements to the fixed point is bijective on
orbits and is no equivariant weak equivalence: orbits are not what the notion compares. -/
theorem discrete_orbit_bijection_not :
    let _ : MulAction (Equiv.Perm Bool) PUnit := MulAction.compHom PUnit
      (1 : Equiv.Perm Bool →* Equiv.Perm PUnit)
    (∀ b b' : Bool, ∃ γ : Equiv.Perm Bool, γ • b = b') ∧
      ¬ IsEquivariantWeakEquivalence
        (discreteHom (Equiv.Perm Bool) (fun _ : Bool => PUnit.unit) fun _ _ => rfl) := by
  intro _
  refine ⟨fun b b' => ⟨Equiv.swap b b', Equiv.swap_apply_left b b'⟩, fun h => ?_⟩
  exact Bool.false_ne_true (((discrete_iff_bijective _ _ _).1 h).1 rfl)

/-! ### Free resolutions -/

/-- The projection from the product with the universal space is an equivariant weak
equivalence. -/
theorem freeResolutionProj_isEquivariantWeakEquivalence (P : Mod SSet.{u} G) :
    IsEquivariantWeakEquivalence (freeResolutionProj P) := by
  change IsWeakEquivalence (fst P.X (universalSpace G))
  have e : fst P.X (universalSpace G) = P.X ◁ toUnit (universalSpace G) ≫ (ρ_ P.X).hom := by
    refine (cancel_mono (ρ_ P.X).inv).1 ?_
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    ext : 1
    · simp
    · exact toUnit_unique _ _
  rw [e]
  exact (isWeakEquivalence_whiskerLeft _ (isWeakEquivalence_toUnit_universalSpace G)).comp
    (isWeakEquivalence_of_isIso _)

/-- The source's kind of example: the orthogonal group acting on the orthonormal frames of a
vector bundle with inner product, resolved by a free action. -/
theorem frameBundle_resolution (n : ℕ) {X : Type} [TopologicalSpace X] (E : X → Type)
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] :
    IsEquivariantWeakEquivalence (freeResolutionProj
      (⟨ContinuousMap.yonedaPresheaf extSimplexTop
        (Bundle.orthonormalFrameBundle n E).TotalSpace⟩ : Mod SSet.{0}
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ)))) :=
  freeResolutionProj_isEquivariantWeakEquivalence _

/-! ### Points -/

/-- The collapse of the universal space is an equivariant weak equivalence, whereas for a group
with two elements no equivariant map goes back from the point: no equivariant homotopy inverse
and no agreement of fixed points is asked. -/
theorem universalSpace_toPoint :
    IsEquivariantWeakEquivalence
        (toPoint (⟨universalSpace (discreteSSet (Equiv.Perm Bool))⟩ :
          Mod SSet.{0} (discreteSSet (Equiv.Perm Bool)))) ∧
      IsEmpty (trivialAction (discreteSSet (Equiv.Perm Bool)) (𝟙_ SSet.{0}) ⟶
        (⟨universalSpace (discreteSSet (Equiv.Perm Bool))⟩ :
          Mod SSet.{0} (discreteSSet (Equiv.Perm Bool)))) := by
  refine ⟨isWeakEquivalence_toUnit_universalSpace _, ⟨fun s => ?_⟩⟩
  have h := (isModHom_iff_smulApp (discreteSSet (Equiv.Perm Bool)) _ _ s.hom).1 inferInstance
    (op ⦋0⦌) (discreteSSet.ofPoint _ (Equiv.swap true false)) PUnit.unit
  exact swap_smulApp_universalSpace_ne (op ⦋0⦌) _ h.symm

/-- A nonempty simplicial set is not weakly equivalent to the empty one, whatever acts. -/
theorem empty_to_point_not :
    ¬ IsEquivariantWeakEquivalence
        (toPoint (trivialAction G ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}))) := by
  intro h
  have e : toUnit ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u}) =
      (⊥ : (𝟙_ SSet.{u}).Subcomplex).ι := toUnit_unique _ _
  have h' : IsWeakEquivalence (toUnit ((⊥ : (𝟙_ SSet.{u}).Subcomplex) : SSet.{u})) := h
  rw [e] at h'
  exact not_isWeakEquivalence_bot_ι _ PUnit.unit h'

/-- The collapse of the nerve of a nontrivial group, with the trivial action, is bijective on
components and is no equivariant weak equivalence. -/
theorem nerve_toPoint (Γ : Type u) [Group Γ] [Nontrivial Γ] :
    Function.Bijective (SSet.mapπ₀ (toPoint (trivialAction G (nerve (SingleObj Γ)))).hom) ∧
      ¬ IsEquivariantWeakEquivalence (toPoint (trivialAction G (nerve (SingleObj Γ)))) := by
  refine ⟨⟨fun a b _ => ?_, fun c => ?_⟩, fun h => ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
    exact congrArg SSet.π₀.mk (nerveEquiv.injective (Subsingleton.elim _ _))
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact ⟨SSet.π₀.mk (nerveEquiv.symm (SingleObj.star Γ)), rfl⟩
  · obtain ⟨γ, hγ⟩ := exists_ne (1 : Γ)
    exact not_isWeakEquivalence_toUnit_nerve_of_map_ne_id (𝟭 (SingleObj Γ))
      (x := SingleObj.star Γ) γ hγ h

/-- The source's group: the orthogonal group of the line acting on itself is not weakly
equivalent to the point by the collapse, since `-1` and `1` lie in different components. -/
theorem orthogonalGroup_one_toPoint_not :
    ¬ IsEquivariantWeakEquivalence (toPoint
      (⟨ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)⟩ :
        Mod SSet.{0}
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin 1) ℝ)))) := by
  intro h
  let r : Matrix.orthogonalGroup (Fin 1) ℝ := ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩
  let one : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin 1) ℝ)).obj (op ⦋0⦌) :=
    (ContinuousMap.const _ 1 : C(HigherBord.ExtSimplex 0, Matrix.orthogonalGroup (Fin 1) ℝ))
  let neg : (ContinuousMap.yonedaPresheaf extSimplexTop
      (Matrix.orthogonalGroup (Fin 1) ℝ)).obj (op ⦋0⦌) :=
    (ContinuousMap.const _ r : C(HigherBord.ExtSimplex 0, Matrix.orthogonalGroup (Fin 1) ℝ))
  have e : SSet.π₀.mk one = SSet.π₀.mk neg :=
    (bijective_mapπ₀_of_isWeakEquivalence h).1 rfl
  have e' := congrArg (SSet.mapπ₀ (HigherBord.orthogonalToGL 1)) e
  have := pos_iff_pos_of_π₀_mk_eq _ _ e' (HigherBord.ExtSimplex.vertex 0)
  have hs : (0 : ℝ) < (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ↔
      (0 : ℝ) < (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := this
  norm_num at hs

end HigherCat.EquivariantWeakEquivalenceSanity
