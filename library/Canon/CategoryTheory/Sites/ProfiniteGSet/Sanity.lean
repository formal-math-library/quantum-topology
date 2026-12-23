import Canon.CategoryTheory.Sites.ProfiniteGSet
import Mathlib.Topology.Category.Profinite.Limits
import Mathlib.Topology.Constructions

universe v u

open CategoryTheory Limits Opposite Topology Filter

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The corepresentable `Hom(c, -)` is a pro-object (a limit over the one-object diagram).
Catalogue: nt-def-pro-object. -/
theorem isProObject_coyoneda (c : C) : IsProObject (op (coyoneda.obj (op c))) := by
  refine ⟨Discrete PUnit.{v + 1}, inferInstance, inferInstance, (Functor.const _).obj c,
    { app := fun _ ↦ 𝟙 _, naturality := fun _ _ _ ↦ by simp }, ⟨?_⟩⟩
  exact
    { lift := fun s ↦ s.π.app ⟨PUnit.unit⟩
      fac := fun s j ↦ by rcases j with ⟨⟨⟩⟩; exact Category.comp_id _
      uniq := fun s m h ↦ (Category.comp_id m).symm.trans (h ⟨PUnit.unit⟩) }

/-- The inclusion `C ⥤ pro-C`, `c ↦ Hom(c, -)`, is fully faithful.
Catalogue: nt-def-pro-object. -/
theorem nonempty_fullyFaithful_lift_coyoneda :
    Nonempty (ObjectProperty.lift (IsProObject (C := C)) coyoneda.rightOp
      isProObject_coyoneda).FullyFaithful :=
  ⟨.ofFullyFaithful _⟩

/-- The empty presheaf, the limit of the empty diagram, is not a pro-object: cofiltered index
categories are nonempty.
Catalogue: nt-def-pro-object. -/
theorem not_isProObject_empty : ¬ IsProObject (op ((Functor.const C).obj PEmpty.{v + 1})) := by
  rintro ⟨I, _, hI, F, π, -⟩
  obtain ⟨i⟩ : Nonempty I := IsCofiltered.nonempty
  exact (show PEmpty from (π.app i).unop.app (F.obj i) (𝟙 (F.obj i))).elim

end CategoryTheory

namespace ContAction

open FintypeCatDiscrete

section Helpers

variable (G : Type) [Group G] [TopologicalSpace G]

/-- A finite set with the trivial `G`-action. -/
def finTriv (T : Type) [Finite T] : ContAction FintypeCat.{0} G :=
  ⟨Action.trivial G (FintypeCat.of T), by
    rw [Action.isContinuous_def]
    exact continuous_snd.congr fun _ ↦ rfl⟩

/-- A profinite set with the trivial `G`-action. -/
def pfTriv (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T]
    [TotallyDisconnectedSpace T] : ContAction Profinite.{0} G :=
  ⟨Action.trivial G (Profinite.of T), by
    rw [Action.isContinuous_def]
    exact continuous_snd.congr fun _ ↦ rfl⟩

/-- For the trivial group every map of finite sets is equivariant. -/
def finHom {X Y : ContAction FintypeCat.{0} PUnit.{1}} (k : X.obj.V ⟶ Y.obj.V) : X ⟶ Y :=
  ObjectProperty.homMk ⟨k, fun g ↦ by
    obtain rfl : g = 1 := Subsingleton.elim _ _
    simp only [map_one, End.one_def, Category.id_comp, Category.comp_id]⟩

/-- For the trivial group every map of profinite sets is equivariant. -/
def pfHom {X Y : ContAction Profinite.{0} PUnit.{1}} (k : X.obj.V ⟶ Y.obj.V) : X ⟶ Y :=
  ObjectProperty.homMk ⟨k, fun g ↦ by
    obtain rfl : g = 1 := Subsingleton.elim _ _
    simp only [map_one, End.one_def, Category.id_comp, Category.comp_id]⟩

/-- The point `x` of a finite set, as a map from the one-point set. -/
def finPt (X : ContAction FintypeCat.{0} PUnit.{1}) (x : X.obj.V) :
    finTriv PUnit.{1} PUnit.{1} ⟶ X :=
  finHom (ConcreteCategory.ofHom (C := FintypeCat) ⟨fun _ ↦ x⟩)

/-- The point `x` of a profinite set, as a map from the one-point set. -/
def pfPt (X : ContAction Profinite.{0} PUnit.{1}) (x : X.obj.V) :
    pfTriv PUnit.{1} PUnit.{1} ⟶ X :=
  pfHom (ConcreteCategory.ofHom (C := Profinite) (ContinuousMap.const _ x))

/-- The fibre product `Z ×_X Y` of profinite sets (trivial action). -/
def pfFib {X Y Z : ContAction Profinite.{0} PUnit.{1}} (g : Z ⟶ X) (f : Y ⟶ X) :
    ContAction Profinite.{0} PUnit.{1} :=
  letI : CompactSpace {p : Z.obj.V × Y.obj.V // g.hom.hom p.1 = f.hom.hom p.2} :=
    isCompact_iff_compactSpace.mp (isClosed_eq (g.hom.hom.hom.hom.continuous.comp continuous_fst)
      (f.hom.hom.hom.hom.continuous.comp continuous_snd)).isCompact
  pfTriv PUnit.{1} {p : Z.obj.V × Y.obj.V // g.hom.hom p.1 = f.hom.hom p.2}

/-- A finite discrete group `G` acting on itself by left translation, a profinite
`G`-set. -/
def pfSelf [Finite G] [DiscreteTopology G] : ContAction Profinite.{0} G :=
  ⟨{ V := Profinite.of G
     ρ :=
      { toFun := fun g ↦ ConcreteCategory.ofHom (C := Profinite)
          ⟨fun x : G ↦ g * x, continuous_of_discreteTopology⟩
        map_one' := ConcreteCategory.hom_ext _ _ fun x ↦ one_mul (x : G)
        map_mul' := fun g h ↦ ConcreteCategory.hom_ext _ _ fun x ↦ mul_assoc g h (x : G) } }, by
    rw [Action.isContinuous_def]
    exact continuous_of_discreteTopology (α := G × G)⟩

end Helpers

section Sites

variable (G : Type) [Group G] [TopologicalSpace G]

/-- Degenerate case: the empty family covers the empty finite `G`-set.
Catalogue: nt-def-the-site-of-finite-g-sets. -/
theorem bot_mem_fsetsTopology_empty :
    (⊥ : Sieve (finTriv G PEmpty)) ∈ fsetsTopology G (finTriv G PEmpty) := by
  have h := Precoverage.generate_mem_toGrothendieck (J := fsetsPrecoverage G)
    (R := (⊥ : Sieve (finTriv G PEmpty)).arrows) ?_
  · rwa [Sieve.generate_sieve] at h
  · rw [fsetsPrecoverage, Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
    intro x
    exact (show PEmpty from x).elim

/-- Degenerate case: the empty family covers the empty profinite `G`-set.
Catalogue: nt-def-the-site-of-profinite-g-sets. -/
theorem bot_mem_pfsetsTopology_empty :
    (⊥ : Sieve (pfTriv G PEmpty)) ∈ pfsetsTopology G (pfTriv G PEmpty) := by
  have h := Precoverage.generate_mem_toGrothendieck (J := pfsetsPrecoverage G)
    (R := (⊥ : Sieve (pfTriv G PEmpty)).arrows) ?_
  · rwa [Sieve.generate_sieve] at h
  · refine And.intro ?_ ?_
    · rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
      intro x
      exact (show PEmpty from x).elim
    · intro _ _ hf
      simp at hf

/-- Non-instance: the empty sieve does not cover the one-point set (trivial group); coverings
are jointly surjective.
Catalogue: nt-def-the-site-of-finite-g-sets. -/
theorem not_bot_mem_fsetsTopology_pt :
    (⊥ : Sieve (finTriv PUnit.{1} PUnit.{1})) ∉
      fsetsTopology PUnit.{1} (finTriv PUnit.{1} PUnit.{1}) := by
  intro h
  have key : ∀ (X : ContAction FintypeCat.{0} PUnit.{1}) (S : Sieve X),
      (fsetsPrecoverage PUnit.{1}).Saturate X S → ∀ x : (forget _).obj X,
        ∃ (Y : ContAction FintypeCat.{0} PUnit.{1}) (f : Y ⟶ X), S f ∧
          x ∈ Set.range ((forget _).map f) := by
    intro X S hS
    induction hS with
    | of X R hR =>
      intro x
      obtain ⟨Y, f, hf, hx⟩ :=
        (Presieve.mem_comap_jointlySurjectivePrecoverage_iff (forget _)).1 hR x
      exact ⟨Y, f, Sieve.le_generate R Y f hf, hx⟩
    | top X => exact fun x ↦ ⟨X, 𝟙 X, trivial, x, by simp⟩
    | pullback X S _ Y f ih =>
      intro y
      obtain ⟨Z, g, hg, z, hz⟩ := ih ((forget _).map f y)
      refine ⟨_, finPt Y y, ?_, PUnit.unit, rfl⟩
      have e : finPt Y y ≫ f = finPt Z z ≫ g := by
        apply (forget _).map_injective
        ext u
        exact hz.symm
      show S (finPt Y y ≫ f)
      rw [e]
      exact S.downward_closed hg _
    | transitive X S R _ _ ih1 ih2 =>
      intro x
      obtain ⟨Y, f, hf, y, rfl⟩ := ih1 x
      obtain ⟨Z, g, hg, z, rfl⟩ := ih2 hf y
      exact ⟨Z, g ≫ f, hg, z, by simp⟩
  obtain ⟨_, _, hf, -⟩ := key _ _ (Precoverage.mem_toGrothendieck_iff.1 h) PUnit.unit
  exact (Sieve.bot_apply _).1 hf

/-- Non-instance: the sieve generated by all points `pt → ℕ → Bool` of the Cantor space is
jointly surjective but does not cover in `G-pfsets` (trivial group): no point is isolated, so no
member is open.
Catalogue: nt-def-the-site-of-profinite-g-sets. -/
theorem points_sieve_not_mem_pfsetsTopology :
    Sieve.generate (Presieve.ofArrows (fun _ : ℕ → Bool ↦ pfTriv PUnit.{1} PUnit.{1})
        (pfPt (pfTriv PUnit.{1} (ℕ → Bool)))) ∉
      pfsetsTopology PUnit.{1} (pfTriv PUnit.{1} (ℕ → Bool)) := by
  intro h
  have hopen : ∀ {A B T : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T]
      {a : A → T} {b : B → T}, IsOpenMap a → Continuous b →
        IsOpenMap (fun w : {p : A × B // a p.1 = b p.2} ↦ w.1.2) := by
    intro A B T _ _ _ a b ha hb U hU
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.1 (hV.mem_nhds hw)
    have h1 : a '' P ∈ 𝓝 (b w.1.2) := by
      rw [← w.2]
      exact ha.image_mem_nhds hP
    filter_upwards [hQ, hb.continuousAt.preimage_mem_nhds h1] with q hq ⟨p, hp, hpq⟩
    exact ⟨⟨(p, q), hpq⟩, hPQ (Set.mk_mem_prod hp hq), rfl⟩
  have key : ∀ (X : ContAction Profinite.{0} PUnit.{1}) (S : Sieve X),
      (pfsetsPrecoverage PUnit.{1}).Saturate X S → ∀ x : (forget _).obj X,
        ∃ (Y : ContAction Profinite.{0} PUnit.{1}) (f : Y ⟶ X), S f ∧
          IsOpenMap ((forget₂ (ContAction Profinite.{0} PUnit.{1}) TopCat).map f) ∧
          x ∈ Set.range ((forget _).map f) := by
    intro X S hS
    induction hS with
    | of X R hR =>
      intro x
      obtain ⟨Y, f, hf, hx⟩ :=
        (Presieve.mem_comap_jointlySurjectivePrecoverage_iff (forget _)).1 (And.left hR) x
      exact ⟨Y, f, Sieve.le_generate R Y f hf, And.right hR hf, hx⟩
    | top X =>
      refine fun x ↦ ⟨X, 𝟙 X, trivial, ?_, x, by simp⟩
      rw [CategoryTheory.Functor.map_id]
      exact IsOpenMap.id
    | pullback X S _ Y f ih =>
      intro y
      obtain ⟨Z, g, hg, hgo, z, hz⟩ := ih ((forget _).map f y)
      let snd : pfFib g f ⟶ Y := pfHom (ConcreteCategory.ofHom (C := Profinite)
        ⟨fun w : {p : Z.obj.V × Y.obj.V // g.hom.hom p.1 = f.hom.hom p.2} ↦ w.1.2, by fun_prop⟩)
      let fst : pfFib g f ⟶ Z := pfHom (ConcreteCategory.ofHom (C := Profinite)
        ⟨fun w : {p : Z.obj.V × Y.obj.V // g.hom.hom p.1 = f.hom.hom p.2} ↦ w.1.1, by fun_prop⟩)
      have e : snd ≫ f = fst ≫ g := by
        apply (forget _).map_injective
        ext ⟨⟨a, b⟩, hab⟩
        exact hab.symm
      refine ⟨_, snd, ?_, ?_, ⟨(⟨(z, y), hz⟩ :
        {p : Z.obj.V × Y.obj.V // g.hom.hom p.1 = f.hom.hom p.2}), rfl⟩⟩
      · show S (snd ≫ f)
        rw [e]
        exact S.downward_closed hg _
      · show IsOpenMap
          (fun w : {p : Z.obj.V × Y.obj.V // g.hom.hom p.1 = f.hom.hom p.2} ↦ w.1.2)
        exact hopen hgo f.hom.hom.hom.hom.continuous
    | transitive X S R _ _ ih1 ih2 =>
      intro x
      obtain ⟨Y, f, hf, hfo, y, rfl⟩ := ih1 x
      obtain ⟨Z, g, hg, hgo, z, rfl⟩ := ih2 hf y
      refine ⟨Z, g ≫ f, hg, ?_, z, by simp⟩
      rw [CategoryTheory.Functor.map_comp]
      exact hfo.comp hgo
  have hnot : ∀ t : ℕ → Bool, ¬ IsOpen ({t} : Set (ℕ → Bool)) := by
    intro t ht
    have hlim : Tendsto (fun n : ℕ ↦ Function.update t n (!t n)) atTop (𝓝 t) := by
      rw [tendsto_pi_nhds]
      intro i
      apply tendsto_atTop_of_eventually_const (i₀ := i + 1)
      intro n hn
      exact Function.update_of_ne (by omega) _ _
    obtain ⟨n, hn⟩ := (hlim.eventually (ht.mem_nhds rfl)).exists
    have := congrFun (show Function.update t n (!t n) = t from hn) n
    simp at this
  obtain ⟨Y, f, hf, hfo, y, -⟩ :=
    key _ _ (Precoverage.mem_toGrothendieck_iff.1 h) (fun _ ↦ false)
  obtain ⟨Z, k, _, ⟨t⟩, rfl⟩ := hf
  have hr : Set.range ((forget₂ (ContAction Profinite.{0} PUnit.{1}) TopCat).map
      (k ≫ pfPt (pfTriv PUnit.{1} (ℕ → Bool)) t)) = {t} := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact rfl
    · rintro rfl
      exact ⟨y, rfl⟩
  exact hnot t (hr ▸ hfo.isOpen_range)

end Sites

section Sheaf

variable (G : Type) [Group G] [TopologicalSpace G] (M : Type) [AddCommGroup M]
  [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]

/-- `F_M(pt) = M^G`: an element `m` is the value of a section over the one-point `G`-set iff it is
`G`-invariant.
Catalogue: nt-def-the-sheaf-fm-of-continuous-g-equivariant-maps-into-a-topolog. -/
theorem exists_equivariantMaps_pt_iff (m : M) :
    (∃ φ ∈ equivariantMaps M (pfTriv G PUnit.{1}), φ PUnit.unit = m) ↔ ∀ g : G, g • m = m := by
  constructor
  · rintro ⟨φ, hφ, rfl⟩ g
    exact (hφ g PUnit.unit).symm
  · intro h
    exact ⟨ContinuousMap.const _ m, fun g _ ↦ (h g).symm, rfl⟩

/-- `F_M(G)` for a finite discrete `G` acting on itself by left translation: a continuous map
`φ : G → M` is a section iff `φ(g) = g • φ(1)` for all `g`.
Catalogue: nt-def-the-sheaf-fm-of-continuous-g-equivariant-maps-into-a-topolog. -/
theorem mem_equivariantMaps_pfSelf_iff [Finite G] [DiscreteTopology G]
    (φ : C((pfSelf G).obj.V, M)) :
    φ ∈ equivariantMaps M (pfSelf G) ↔ ∀ g : G, φ g = g • φ (1 : G) := by
  constructor
  · intro h g
    have := h g (1 : G)
    rwa [show ConcreteCategory.hom ((pfSelf G).obj.ρ g) (1 : G) = g from mul_one g] at this
  · intro h g s
    rw [show ConcreteCategory.hom ((pfSelf G).obj.ρ g) s = g * (show G from s) from rfl, h, h s,
      mul_smul]

/-- `F_M(G) ≃ M` for a finite discrete `G` acting on itself by left translation: evaluation at
`1` is a bijection.
Catalogue: nt-def-the-sheaf-fm-of-continuous-g-equivariant-maps-into-a-topolog. -/
theorem bijective_equivariantMaps_pfSelf_eval_one [Finite G] [DiscreteTopology G] :
    Function.Bijective (fun φ : equivariantMaps M (pfSelf G) ↦ φ.1 (1 : G)) := by
  constructor
  · intro φ ψ e
    refine Subtype.ext (ContinuousMap.ext fun (g : G) ↦ ?_)
    rw [(mem_equivariantMaps_pfSelf_iff G M φ.1).1 φ.2 g,
      (mem_equivariantMaps_pfSelf_iff G M ψ.1).1 ψ.2 g]
    exact congrArg (g • ·) e
  · intro m
    refine ⟨⟨⟨fun g : G ↦ g • m, continuous_of_discreteTopology (α := G)⟩, ?_⟩, one_smul G m⟩
    rw [mem_equivariantMaps_pfSelf_iff]
    intro g
    show g • m = g • (1 : G) • m
    rw [one_smul]

/-- Degenerate case: `F_M(∅) = 0`.
Catalogue: nt-def-the-sheaf-fm-of-continuous-g-equivariant-maps-into-a-topolog. -/
theorem subsingleton_equivariantMaps_empty :
    Subsingleton (equivariantMaps M (pfTriv G PEmpty)) :=
  ⟨fun _ _ ↦ Subtype.ext (ContinuousMap.ext fun s ↦ (show PEmpty from s).elim)⟩

end Sheaf

end ContAction

