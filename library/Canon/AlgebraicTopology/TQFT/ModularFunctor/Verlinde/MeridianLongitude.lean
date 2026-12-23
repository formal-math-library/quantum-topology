import Canon.Topology.ThreeManifold.Lagrangian.Surface
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.ContinuousMap.Basic


noncomputable section

def torusMeridian : C(Circle, Circle × Circle) := ⟨fun z => (z, 1), by fun_prop⟩

def torusLongitude : C(Circle, Circle × Circle) := ⟨fun z => (1, z), by fun_prop⟩
