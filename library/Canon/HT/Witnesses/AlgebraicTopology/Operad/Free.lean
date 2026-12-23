import Canon.AlgebraicTopology.Operad.Free
import Canon.AlgebraicTopology.Operad.Free.Sanity

universe u

open CategoryTheory Opposite Simplicial

namespace HT.Witnesses.AlgebraicTopology.Operad.Free

/-- The power operad `C^I`: `C^I(j) = I → C(j)`, every structure map coordinatewise. -/
def powOperad (C : UnreducedOperad.{u}) (I : Type) : UnreducedOperad.{u} where
  ops n := I → C.ops n
  top _ := Pi.topologicalSpace
  one _ := C.one
  relabel e c i := C.relabel e (c i)
  comp js c d i := C.comp js (c i) fun l => d l i
  continuous_relabel e := continuous_pi fun i =>
    (C.continuous_relabel e).comp (continuous_apply i)
  continuous_comp js := continuous_pi fun i => by
    change Continuous ((fun p : C.ops _ × (∀ l, C.ops (js l)) => C.comp js p.1 p.2) ∘
      fun a : (I → C.ops _) × (∀ l, I → C.ops (js l)) => (a.1 i, fun l => a.2 l i))
    exact (C.continuous_comp js).comp (by fun_prop)
  relabel_refl c := funext fun i => C.relabel_refl (c i)
  relabel_trans e f c := funext fun i => C.relabel_trans e f (c i)
  one_comp c := funext fun i => C.one_comp (c i)
  comp_one c := funext fun i => C.comp_one (c i)
  comp_assoc js ls c d e := funext fun i =>
    C.comp_assoc js ls (c i) (fun l => d l i) fun m => e m i
  comp_relabel_left e js c d := funext fun i => C.comp_relabel_left e js (c i) fun l => d l i
  comp_relabel_right js js' τ c d := funext fun i =>
    C.comp_relabel_right js js' τ (c i) fun l => d l i

/-- Reindexing `C^I → C^J` along `f : J → I`, an operad map. -/
def powMap (C : UnreducedOperad.{u}) {I J : Type} (f : J → I) :
    (powOperad C I).Hom (powOperad C J) where
  app n := ⟨fun (c : I → C.ops n) j => c (f j), continuous_pi fun j => continuous_apply (f j)⟩
  map_one := rfl
  map_relabel _ _ := rfl
  map_comp _ _ _ := rfl

/-- The chaotic-nerve simplicial operad `E(C)` of a discrete operad `C`: `E(C)_m = C^{[m]}`,
`θ^*` reindexing along `θ : [m'] → [m]`; `E(C)[n]` is the nerve of the chaotic groupoid on
`C(n)`. -/
def chaotic (C : UnreducedOperad.{u}) [∀ n, DiscreteTopology (C.ops n)] :
    SimplicialOperad.{u} where
  level m := powOperad C (Fin (m.unop.len + 1))
  discrete m n := inferInstanceAs (DiscreteTopology (Fin (m.unop.len + 1) → C.ops n))
  map θ := powMap C θ.unop.toOrderHom
  map_id _ _ _ := rfl
  map_comp _ _ _ _ := rfl

instance (n : ℕ) : DiscreteTopology (Operad.associative.toUnreducedOperad.ops n) := ⟨rfl⟩

/-- The Barratt–Eccles simplicial operad `E = E(Ass)`: `E_m(n) = Σₙ^{m+1}` with the associative
operad's structure coordinatewise, `E[n]` the nerve of the chaotic groupoid on `Σₙ` (the standard
`Σ`-free `E∞` simplicial operad). -/
def beOperad : SimplicialOperad.{0} := chaotic Operad.associative.toUnreducedOperad

/-- `E` is not a constant simplicial operad: the faces `d₀, d₁ : E_1(2) → E_0(2)` differ on the
edge `(1, (0 1))` of `E[2]`. -/
theorem beOperad_faces_ne : ∃ x : (beOperad.level (op ⦋1⦌)).ops 2,
    (beOperad.map (SimplexCategory.δ (n := 0) 0).op).app 2 x ≠
      (beOperad.map (SimplexCategory.δ (n := 0) 1).op).app 2 x := by
  refine ⟨fun i : Fin 2 => if i = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1,
    fun h => OperadFreeSanity.swap_ne_one ?_⟩
  exact (congrFun h 0 : _)

/-- `E` is `Σ`-free: `Σₙ` acts on `E_m(n) = Σₙ^{m+1}` by left multiplication in each coordinate. -/
theorem beOperad_isSigmaFree : beOperad.IsSigmaFree :=
  (OperadFreeSanity.isSigmaFree_iff_level _).2 fun _ n σ c hc =>
    OperadFreeSanity.isSigmaFree_of_isAInfinity _ OperadFreeSanity.isAInfinity_associative n σ
      (c 0) (congrFun hc 0)

/-- The augmentation `E → Com` of the Barratt–Eccles operad to the constant commutative operad,
collapsing every `E_m(n)` to the point `Com(n)`. -/
def beAug :
    SimplicialOperad.Hom beOperad
      (OperadFreeSanity.const OperadFreeSanity.comm.toUnreducedOperad) where
  app _ := ⟨fun _ => ⟨fun _ => PUnit.unit, continuous_const⟩, rfl, fun _ _ => rfl,
    fun _ _ _ => rfl⟩
  naturality _ _ _ := rfl

end HT.Witnesses.AlgebraicTopology.Operad.Free
